<!-- STATE
Round-two follow-up (rank 8, ticket #28), session started 08:46 UTC 1 December 2026.
Done: brief, vision statement, this report, synthesis (summary, H16, H18, H23, O x P, follow-up 8), ticket #28 merge notes, findings A7, A10, A 4.6, A20, A21, O6, #13 F16, R F10, F12, I8, B3 read.
Plan: (1) reading workflow: Park-Lubinski-Benbow 2013 and aptitude spread; Sinha-Kapur 2021 and Alfieri 2011 moderators, He 2025, Tetzlaff 2025; proof-level attempt-first search; accounts of fading; aptitude x guidance sources already cited (Kowollik 2009 results, Schwaighofer 2016, Whitener 1989); housekeeping lookups. (2) draft the new section, body changes, summary, housekeeping. (3) attack by agents that did not write it. (4) answer objections, check corrections, finish.
Next: launch the reading workflow.
-->
# Field P report

*Individual differences (ticket #28).*

## Summary for the owner

**What was done.** Agents read the research on whether learners differ in ways that should change what is best for each: traits crossed with teaching, per-learner speed and forgetting, prover habits, passion and personality. Each candidate faced one test (section 1.3): measurable in one person, changes which teaching works, adds to routing on present knowledge, studied in people like Archē's. About 75 of 150 sources were read in full or in part; none studied adults who study proof-based mathematics for years. Five agents attacked every finding; all 70 objections are answered (section 7).

**Findings, and what each means for Archē.**

1. **Apart from present knowledge, no trait has an independently replicated crossover on learning outcomes** (P1). The nearest candidate is a rule-seeking or example-memorising orientation, crossed with example order in laboratory categories. *For Archē:* steer teaching by knowledge. *Confidence:* medium-high; low that none exists (tests far too small).
2. **Routing on knowledge beat yoked or pooled non-adaptive controls in short tutor studies, but beat a fixed sequence only once** (P2). *For Archē:* support thins as knowledge shows; a good fixed default may do nearly as well. *Confidence:* medium against no adaptation; low against a good fixed sequence.
3. **Learners differ a lot in where they start; differences in speed per practice opportunity are unsettled** (P3). *For Archē:* estimate hours from the learner's gap on each unit. *Confidence:* medium on starts; low on speed.
4. **For forgetting, what the unit is predicts more than who the learner is** (P4). *For Archē:* model forgetting by kind of unit, any learner factor shrunk towards it. *Confidence:* medium for word lists; unknown for proofs.
5. **Personalised review and cold-start estimates rest on pooled data; tutor routing used authored rules** (P5). *For Archē:* Q109 binds review most; pooled models compute normed learner parameters, and whether proposal P1 forbids computing or only showing them is the owner's ruling. *Confidence:* medium; low on an authored fallback's cost.
6. **Prover habits are observed within courses, not shown stable across areas, and no typology was tested as a teaching rule** (P6). *For Archē:* read a "leaning" per area and period; store no type. *Confidence:* medium; low on stability.
7. **Pushing against a habit was never tested; generic training in explaining proofs to oneself worked** (P7). *For Archē:* teach it to everyone; habit-keyed prompts are a prototype question. *Confidence:* medium; low for habit-keyed rules.
8. **What learners prefer or believe helps them is an unreliable guide** (P8). *For Archē:* taste may choose what is offered, not the method. *Confidence:* medium for groups; low for one person.
9. **Hours barely separate harmonious from obsessive passion; no study crosses passion with teaching on learning** (P9). *For Archē:* no passion score; design for autonomy, without recognition. *Confidence:* medium; low to medium on the design advice.
10. **Personality and curiosity predict grades; one unreplicated crossover with learner control; age does not reverse spacing** (P10). *Confidence:* medium; low on the crossover.
11. **"Proof experience" can be treated as knowledge read from work; the warrant reversal is untested and the nearest evidence mixed** (P11). *Confidence:* medium on the first part (inference); low on the reversal.

**Where O meets P.** Knowledge sets how much help a learner needs; that it sets the climb from examples is an untested analogy. The orientation crossing makes a prototype test worth running (section 3).

**What stays unknown.** Learners who study for years; any trait interaction in proof; how few observations a learner parameter needs; whether pushing against a habit helps.

**Ideas not considered before.**
- The four-step test as a gate on every profile field other than present knowledge, whose own evidence is weak at steps 3 and 4.
- Hours as the learner's gap on a unit divided by the unit's rate per opportunity, times minutes per opportunity.
- Forgetting by kind of unit; a "leaning" computed within one area and window.
- Text that asks the reader to imagine should come with a picture or verbal alternative (inference, untested).
- Any learner parameter estimated against a population is a normed comparison, computed if not shown.

## Contents

1. What this report is, and how to read it
2. Findings P1 to P11
3. Where field P meets field O
4. What the findings say about each hypothesis
5. The case study's questions
6. What was left out, and follow-ups
7. Objections and answers
8. Sources and how they were read
9. How this report was made

## 1. What this report is, and how to read it

### 1.1 The question

Field P asks whether a learner's cognitive or psychological profile should change what "optimal" means, so that different learners have different best paths through the same library. Two prior reports of this wave already touched it: field O (O6 and its section 3) on learning styles and the expertise-reversal meta-analysis, and field A (A6 and A7) on learner control and expertise reversal. This report cites them as reports of the wave and does not repeat their reading. Where it relies on a claim from them without re-reading the source, it says "known from the field O (or A) report".

The report keeps only what could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted.

### 1.2 Labels

H1 to H27 are the hypotheses of the vision statement. Its nine proposals not yet ruled on are numbered as in the case study (its section 1.2): proposal P1 no points, streaks or comparison between learners; P2 the profile drawn only from ordinary work after the entrance examination; P3 AI spent at authoring, not at each act; P4 three content states; P5 one unit of one kind, the lesson computed; P6 every connection with a reason; P7 estimated hours kept out of the daily view; P8 alternative proofs in Archē's own Lean; P9 gaps on routes set build order. To avoid a clash, this report always writes "proposal P1" for a proposal and plain **P1** to **P11** for its own findings. Q numbers are the case study's questions.

**Grading.** After each finding a bracket gives the kind of evidence and who was studied:

- `C` controlled study (conditions compared, usually at random); `C-review` a meta-analysis or review of controlled studies; `O` observation (interviews, case studies, surveys, logs, correlational studies); `T` expert testimony (theory, reviews in prose, mathematicians' accounts); `I` this report's own inference.
- Who was studied: *pupils* (school), *undergraduates* ("maths" or "not maths"), *graduate students*, *mathematicians*, or *other:* named exactly.

Section 8 says how each source was read: read in full, read in part, abstract only, search snippet only, known only from another source's account, or recalled, not opened. A figure in a finding that rests on a source not read in full or in part says so. Sources first found by an attacking agent (section 7) are marked so in section 8.

### 1.3 The test a profile variable must pass

A trait that predicts how well people learn does not, by that alone, change what is best for any one of them. A variable may change a learner's path only if there is evidence for all four steps:

1. **Measurable in one person.** It can be measured reliably in one learner, from what Archē could observe or ask.
2. **Interacts with a teaching choice.** It changes which teaching works. An *ordinal* interaction means one method helps one group more than another but is never worse for anyone. A *crossover* (disordinal) interaction means the best method flips between groups. A crossover forces different paths on learning. An ordinal interaction can still justify routing when the default costs some learners time, which matters to people who study for hours a day; and where the stronger learners gain more (an "enhancer" pattern), the question is whether the method fails the weaker, not which default to pick.
3. **Adds to routing on knowledge.** Routing on present knowledge plus the variable beat routing on knowledge alone; or, where no knowledge routing exists, routing on the variable beat no routing.
4. **Population close enough.** The people studied resemble adults who study proof-based mathematics for years.

Present knowledge is the default and is not put through this test, but its own evidence is also weak at step 4 and in places at step 3 (**P2**). Crystallised ability and prior achievement are counted here as present knowledge, since both measure what has been learned.

A missing interaction in a small study is not evidence of none: early aptitude researchers warned that a test of an interaction needs more than 100 learners in each condition (Cronbach and Snow 1981, as reported by Edelsbrunner et al. 2025). Most studies below are far smaller.

**One warning for every finding.** Almost no study ran beyond a few weeks; almost none used proofs. Most "learners" are school pupils, undergraduates in other subjects, online crowd workers, or adult trainees.

## 2. Findings

### P1. Apart from present knowledge, no trait has an independently replicated crossover on learning outcomes; the nearest candidate is a learning orientation crossed with the order of examples

**What was found.**

- *The history of the search.* Aptitude–treatment interaction (ATI) research, the study of whether a learner's traits change which teaching works for them, began in the 1950s. A 1987 review summarised it: "this research has yielded and continues to yield little in the way of clearcut, replicable results"; "a consistent finding of ATI studies was that students' familiarity with the subject matter being taught is important ... regardless of any other intervening personological variables" (Driscoll 1987, read in full, citing Tobias 1976). A 1979 review of studies with pupils with disabilities found only four significant crossovers and judged the concept "nonvalidated" (abstract only).
- *A 2025 methods paper's summary.* Researchers of the expertise-reversal effect write: "The finding that treatment effects depend on learners' level of domain expertise is perhaps the only instance of differential effectiveness that tends to generalize across different subjects, age groups, and learning outcomes" (Edelsbrunner et al. 2025, read in part, section 1). The paper's own argument is that linear models can miss interactions that are there, and that ceiling effects can create or hide them. In its own demonstration data (593 pupils, a reasoning training), the conventional model's significant moderator was reasoning ability, an ordinal pattern in which abler pupils gained more, not prior knowledge (section 3 of the paper, first checked by an attacking agent and confirmed by this report).
- *The best crossover with a cognitive trait.* In a randomised trial with at-risk fourth graders over 12 weeks, both fraction supplements beat the control by large effects, and working memory moderated which helped *more*, on number-line estimation only, in about 163 children across the two intervention arms. The authors' illustrative estimates are 0.61 favouring the conceptual version at the sample's 10th percentile of working memory and 0.52 favouring the fluency version at the 90th; the conceptual advantage was significant only about 2 standard deviations below the sample's mean. The authors call it a "dramatic illustration" that needs "corroborating studies", and note that it contradicted the same group's earlier finding (Fuchs et al. 2014, read in part). The group's next trial found working memory moderating a different contrast (Fuchs et al. 2016, abstract only). No independent replication was found.
- *The one line close to proof.* Stanford students with high scores on a short analytical-reasoning subscale gained on transfer problems after a logic course taught with diagrams and sentences (Hyperproof) and lost after a purely syntactic course (interaction F(1, 26) = 9.45). The study had 35 completers in two intact classes, no random assignment, and dropout of 27% and 41%; the low scorers' reversal was not tested (Stenning, Cox and Oberlander 1995, read in part). The same Edinburgh group reports a replication in teaching syllogisms (Monaghan and Stenning 1998, known from Monaghan et al. 1999; Monaghan 2000, thesis, read in part). This report does not count it as an independent replication: it is the same group; its outcome was errors and tutor interventions *while learning* a method in one hour, with no learning or transfer test; on each measure taken alone the pattern is ordinal; and it had 17 students in four cells with six groupings tried. A Gothenburg follow-up had no second method (Monaghan et al. 1999, read in part), and its authors note that such results have "often failed to replicate from task to task". The 1995 authors drew a different conclusion from routing: they "tend towards the view that students should be encouraged to broaden their representational repertoires".
- *The nearest candidate: a learning orientation.* Some people learning categories tend to seek a rule, others to memorise examples; the tendency is consistent across laboratory tasks and unrelated to working memory (Herzog and Goldwater 2025, read in part; 96 adult crowd workers). Two lines of work cross it with the order of examples. When learners chose their own orientation, blocking examples tended to help rule-seekers and interleaving helped memorisers (Little, Nepangue and Longares 2025, Experiments 1a and 1b, abstract only and as described in Little and Nepangue 2025; Goldwater et al. 2018, abstract only: "the effectiveness of task structure manipulations (e.g., the sequence of learning exemplars) depended on the learners' strategies"). When the orientation was instructed, the same crossing appeared and replicated across two experiments, with one simple effect significant in each (Little and Nepangue 2025, read in part; 201 adults in the first experiment, about 290 analysed in the second). The limits: artificial categories; each group's advantage is on a different measure; blocked against interleaved is not example-first against statement-first; and the orientation can be flipped by a prompt, so its authors say it is not a trait "in the same sense as personality and intelligence".
- *Adult training.* A meta-analysis of interactions between general cognitive ability and how structured training is concluded: "small ATIs exist but ... the effects vary in size and nature depending on the criterion ... it is not worthwhile to tailor the structure of training based on trainees' general cognitive ability" (Kowollik 2009, dissertation, read in part). Its introduction reports older crossovers between crystallised ability and instructional structure (Dansereau et al. 1979; Sharps 1974), which this report counts under present knowledge (section 1.3), and a meta-analysis of 11 studies in which high prior achievers gained *more* from added support (Whitener 1989), the opposite of expertise reversal; the 60-experiment meta-analysis of Tetzlaff et al. (2025, known from field A and O) outweighs it. Personality interactions are in **P10**.
- *Other traits, mostly ordinal and unreplicated.* Low working memory learners were hurt more by irrelevant pictures and high working memory learners not at all (Sanchez and Wiley 2006, known only from Sana and Fenesi 2025, which also claims working memory moderates retrieval practice and spacing). Children with mathematics difficulties but high working memory benefited more from strategy instruction (Swanson et al. 2015, abstract only, found by an attacking agent), an enhancer pattern. In 332 sixth graders, dynamic visualisations compensated for lower reasoning and spatial ability, and adaptive difficulty for low interest (Learning and Instruction 2025, abstract only, found by an attacking agent). For spatial ability the evidence is mixed in direction: a meta-analysis found low-spatial learners helped more by dynamic and three-dimensional pictures (Höffler 2010, abstract only), but a later review counts five studies with no interaction and four with high-spatial learners gaining more (Kühl et al. 2022, read in part). Shifting ability and fluid intelligence, not working memory, reduced the benefit of worked examples for 76 undergraduates (Schwaighofer et al. 2016, abstract only; form not stated). A review of ATI studies claims abler students learn best from less structure and weaker ones from more (Clark 1980, 1982, abstracts only; the studies reviewed were not seen). One crossover of visual or verbal style with text plus pictures against text plus text is reported (Riding and Douglas 1993, known only from Höffler et al. 2017). One marginal interaction of locus of control with rule-first against example-first teaching of college mathematics is reported (via Pashler et al. 2008, known from field O), and one study crossing order with a "sensing" or "intuitive" style found none (Cook et al. 2009, known from field O).
- Declared learning styles, the oldest proposal, have no support in adequate tests (known from the field O report, O6: Pashler et al. 2008; Clinton-Lisell and Litzinger 2024; Rogowsky et al. 2015, 2020).

**What it means for Archē.** The rules that choose a proof, an explanation or an order (Q44, Q59, Q128, Q140) should read present knowledge. No cognitive trait has earned a routing rule. Where a trait moderates in a compensating way (the weaker gain more), one default suited to the weaker learner may serve, though it may cost the stronger time (section 1.3); where the stronger gain more, the thing to watch is whether a method fails the weaker. The learning orientation is the one candidate worth a prototype test (section 6), because it is observable in ordinary work. The absence of a replicated crossover is not proof that no trait matters: the tests were small, short and far from proof.

**Confidence.** Medium-high that no trait other than knowledge is established as a routing key. Low that none exists.

[C-review, C, T; pupils (at-risk fourth graders, sixth graders), undergraduates (not maths: logic, linguistics, statistics), other: adult crowd workers and psychology students, other: adult trainees, other: pupils with disabilities; H16, H22, H23, Q44, Q55, Q59, Q128, Q140; Driscoll 1987, Edelsbrunner 2025, Fuchs 2014, Fuchs 2016, Stenning 1995, Monaghan 1999, Monaghan 2000, Herzog–Goldwater 2025, Little–Nepangue 2025, Little–Nepangue–Longares 2025, Goldwater 2018, Kowollik 2009, Sana–Fenesi 2025, Swanson 2015, the 2025 scaffolding trial, Höffler 2010, Kühl 2022, Schwaighofer 2016, Clark 1980, 1982, Höffler 2017, EJ204370 (1979); field O report for learning styles, Pashler, Cook]

### P2. Routing on present knowledge beat yoked or pooled non-adaptive controls in short tutor studies; against a fixed sequence it won once, tied once and matched once

**What was found.**

- *Adaptive fading of worked examples in a geometry tutor.* Worked-out steps were withdrawn when a knowledge-tracing estimate of the pupil's mastery of each theorem passed .7, and returned when it fell below .5. In a laboratory study with 57 German pupils in grades 9 and 10 (two sessions a week apart), adaptive fading beat the pooled fixed-fading and problem-solving conditions on transfer (52% against 41%, η² = .09; a week later 49% against 38%, η² = .08); adaptive against fixed alone was not tested. In a classroom study (51 US ninth graders, three weeks, heavy attrition), adaptive fading did not differ from the others on the immediate test and beat only plain problem solving on the delayed test (d = .91); the authors suggest "the fixed fading procedure was already near optimal" (Salden, Aleven, Renkl and Schwonke 2008, conference version read in full). The later journal abstract claims "adaptive fading over fixed fading over problem solving" in both experiments (Salden et al. 2010, abstract only; full text not obtained, so it is unknown whether it re-analysed the data).
- *Rapid knowledge probes in an algebra tutor.* Instruction tailored by short probes of what the learner could do next, combined with the learner's rating of mental effort, beat the same instructions given to a yoked partner, who received another learner's adaptive sequence (Kalyuga and Sweller 2005, abstract only). One account gives effect sizes 0.55 on knowledge gains and 0.69 on efficiency (Kalyuga 2007, read in part); another calls the knowledge result "marginally significant" (Shareghi Najar, Mitrovic and McLaren 2015). An earlier tailored-against-yoked study gave 0.46 on knowledge gains (Kalyuga and Sweller 2004, Experiment 4, as reported by Kalyuga 2007). The probe correlated up to .92 with a full test and took a fifth to two-fifths of the time (Kalyuga and Sweller 2004, abstract only; grades 9–10). The same review reports further adaptive-against-non-adapted wins in kinematics and in air-traffic-control training (effect size 0.58 in one), with a learner-controlled, preference-based procedure doing as well as the system-controlled one (Kalyuga 2007's account of Kalyuga 2006 and Salden et al. 2004, 2006).
- *Adaptive choice of examples and problems for undergraduates.* In one 100-minute session of database queries, 46 New Zealand undergraduates were randomised to a fixed alternation of worked examples and problems or to a selector that chose an example, a faded example or a problem from the help the learner had needed and their rating of mental effort. The adaptive group gained more (normalised gain 73% against 56%, d = 0.75), on procedural questions but not conceptual ones, in less time (59 against 74 minutes), and saw far fewer examples (Shareghi Najar, Mitrovic and McLaren 2015, read in full). Another adaptive selector matched a fixed sequence in learning with fewer activities (2020 study, abstract only). The same group's 2016 journal article, titled as showing that adaptive selection "leads to better learning outcomes than a fixed curriculum", probably reports the 2015 study; its abstract adds that novices in the adaptive condition learnt faster and advanced students learnt more (Shareghi Najar et al. 2016, abstract seen only through a summarising fetch tool; FETCH).
- *Beyond single sessions.* Year-long individualisation of reading instruction by assessed skill beat a non-individualised programme in a cluster-randomised trial of 448 pupils (Connor et al. 2011, abstract only, found by an attacking agent). A meta-analysis of 30 adaptive-training publications in a military context found that adapting difficulty helped most, then adaptive scaffolding, then remediation (Fraulini et al. 2024, abstract only).
- Able pupils accelerated outperformed non-accelerated same-age peers (g = 0.70) and did not differ from the older peers they joined (g = 0.09) (Steenbergen-Hu, Makel and Olszewski-Kubilius 2016, read in part from a mirror copy). Placement is by attainment and ability, and the comparison is with peers on a less advanced course, so this is weak support for routing on knowledge (I).
- The general pattern, that help which aids newcomers can hinder knowledgeable learners, is known from the field A and O reports (A7, O6: Tetzlaff et al. 2025, 60 experiments).
- Affect-sensitive tutoring, which adapts to a learner's momentary state, is reported effective for low-knowledge learners (Graesser 2014, abstract only, found by an attacking agent). That is a state, not a trait, and the reported benefit is tied to knowledge.

**What it means for Archē.** Present knowledge is the learner variable with the most direct evidence that adapting to it helps, though two of the studies routed on performance relative to self-rated effort, not knowledge alone. Against no adaptation, or a yoked partner, the evidence is fairly consistent; against a well-designed fixed sequence it is one small win in one session. This supports H22's premise and a lesson computed for each learner (proposal P5) whose support thins as the record shows knowledge, while warning that a good fixed default may do nearly as well and that the gain may be in time.

**Confidence.** Medium that adapting to knowledge is no worse and often better than no adaptation; low that it beats a well-designed fixed sequence; nothing on proofs or adults studying for years.

[C, C-review; pupils (geometry, algebra, reading), undergraduates (not maths: databases), other: military and air-traffic-control trainees; H16, H17, H22, H23, proposal P2, proposal P5, Q140; Salden 2008, 2010, Kalyuga–Sweller 2004, 2005, Kalyuga 2007, Shareghi Najar–Mitrovic–McLaren 2015, EJ1248039 (2020), Connor 2011, Fraulini 2024, Steenbergen-Hu 2016, Graesser 2014; field A and O reports for Tetzlaff 2025]

### P3. Learners differ a lot in where they start; how much they differ in speed per practice opportunity is unsettled

**What was found.**

- Across 27 datasets from tutors and online courses (6,946 learners, 1.3 million observations; 16 in mathematics; 11 at college level), a learner in the bottom half of initial knowledge needed about 13.1 practice opportunities to reach 80% mastery of a component, against 3.7 for the top half. By learning rate, the slower half needed about 7.9 opportunities and the faster half 6.9. The spread of the per-student rate (median standard deviation 0.015 log odds) was far smaller than the spread between components (0.102). Mathematics showed less rate variation than language (Koedinger, Carvalho, Liu and McLaughlin 2023, read in part: whole main text, supplement not read). The authors add that "learning opportunities are much more predictive of learning outcomes than calendar time". All items were "selected responses or short constructed responses that are automatically scored".
- Two replications with the same model and the same kind of data agree: in about 15,000 school pupils on MATHia geometry (Simpson, Norberg and Fancsali 2024, read in part), and in 7,161 users of a test-preparation app (a 2026 preprint by the company's own staff, read in part; its components were unique to each learner, so learner and component effects could not be separated).
- A 2026 reanalysis of 26 of the 27 datasets found the estimate of rate spread "inflates by a median of 118%" (over 20 datasets) when each learner's practice on a component is cut at ten attempts, and is several times larger (median +233%, in 9 datasets) when short and long sequences are fitted apart; in some datasets the rate spread approached or exceeded the spread between components. Mastery-based tutors stop faster learners earlier, so "comparing such slopes across students mixes information about how fast learners improve with information about how long they kept practicing". The authors say their results "do not establish that students learn at substantially different rates", and that the concern applies to the replications too (Lee et al. 2026, read in full).
- In knowledge tracing on two algebra datasets, giving each student their own speed of learning improved prediction on unseen students a little (root mean square error 0.3627 to 0.3612; 0.3629 to 0.3585), while giving each their own starting knowledge did not (Yudelson, Koedinger and Gordon 2013, read in full). That points the other way from the result above, in a different model family. Fitted to each learner's own data after the fact, per-learner parameters implied that about a fifth of 265 pupils did about double the practice they needed and about a sixth were advanced too early; the fits were in-sample, about 70 attempts per learner, and the authors ask "how long a diagnostic period is required" (Lee and Brunskill 2012, read in full). Per-learner estimates "do not directly transfer well from one tutor lesson to another" (Eagle et al. 2016, abstract only). Models that assume equal rates make systematic errors for most learners, and a learner-level adaptive term improved accuracy in six datasets (Eglington and Pavlik 2022, abstract only, found by an attacking agent).
- Among healthy adults learning Lithuanian–English word pairs, a learning-efficiency score was "reliable" over 30 hours (281 adults) and over three years (46) (Zerr et al. 2018, abstract only). A summarising fetch of the full text gave retest correlations of about .68 and .70; these figures were not checked against the text. Quick learners also forgot less. That is a trait in the sense of step 1, on a task far from mathematics practice, and no teaching choice was varied.
- Mastery learning did not shrink differences in time to mastery (Arlin 1984, abstract only), against Bloom's claim, which Koedinger et al. note was never tested.

**What it means for Archē.** For Q46: hours differ a lot by starting knowledge, which H22 tracks; whether they differ as much by speed is unsettled (I). In the model behind these studies, opportunities to mastery are the learner's gap to mastery on a unit divided by the unit's gain per opportunity; an hour estimate could follow that form, with the unit's rate authored and later pooled, then minutes per opportunity (I). The unit-level rates vary widely in the source data, so authored ones will be very uncertain. A per-learner speed factor should start at one and move as fast as its uncertainty allows: moving too slowly over-practises fast learners and advances slow ones too early, moving too fast chases noise (I). Because Archē's learners choose how long to work on a unit (H19), a speed estimated from Archē's logs would carry the tutors' confound of speed with persistence (I). Nothing here concerns proofs, whose "opportunities" are not short scored items.

**Confidence.** Medium that starting differences are large. Low on the size of speed differences, and on anything for proofs.

[O (secondary modelling of logs), I; pupils, undergraduates (mixed subjects), other: users of a test-preparation app, other: healthy adults (paired associates); H13, H16, H19, H22, H23, proposal P7, Q46, Q109; Koedinger 2023, Simpson 2024, Beauchesne 2026, Lee 2026, Yudelson 2013, Lee–Brunskill 2012, Eagle 2016, Eglington–Pavlik 2022, Zerr 2018, Arlin 1984]

### P4. For forgetting, what the unit is predicts more than who the learner is; a learner's rate is stable within one kind of material and moderately consistent across kinds

**What was found.**

- An adaptive fact-learning system estimates a forgetting rate for each learner and item. Over three weekly sessions, a learner's mean rate for vocabulary was stable (correlations 0.76 to 0.86), and correlated 0.38 to 0.63 across kinds of material (vocabulary, maps, biology, flags), all significant; the authors write that "preserving estimated rates of forgetting between study sessions of different types of material is more complicated". They note ceiling effects that may inflate the within-vocabulary stability, and vocabulary always came first in a session (Sense, Behrens, Meijer and van Rijn 2016, read in full; 67 psychology undergraduates).
- Working memory capacity and general cognitive ability did not predict the forgetting rate; the rates estimated during learning did predict delayed recall (Sense, Meijer and van Rijn 2018, read in part; 66 undergraduates; the null is inconclusive).
- In logs of about 140,000 Dutch secondary pupils learning vocabulary, predictions based on the fact ("what") generally beat those based on the learner ("who"); adding the learner did not improve the forgetting prediction beyond the fact, but learner-level predictions beat a domain average, and fact plus learner was best for predicting accuracy (van der Velde, Sense, Borst and van Rijn 2024, read in part; a simulation on logs, no learning outcome measured). In a preregistered experiment, all four kinds of starting estimate (fact, learner, both, domain average) raised accuracy during learning by about 7 points without changing the delayed test; in a second experiment with more varied items, fact-level estimates from other learners' data raised delayed-test accuracy on studied items by 6.8 points (95% interval 3.4 to 10.5), though the number of items recalled did not change (van der Velde et al. 2021, read in part).
- Personalised review in a grade-8 Spanish course (179 pupils, one semester) beat massed study by 16.5% and a one-size spacing scheme by 10.0% on a test 28 days after the course (d = 0.88 against generic spacing). The model combined item difficulty, learner ability and study history, and its learner-ability factor varied as widely as item difficulty. The authors "acknowledge that our design confounded personalization and the coarse temporal distribution of review": review gaps averaged 4.7 days against 1.7 for the generic scheme (Lindsey, Shroyer, Pashler and Mozer 2014, main text read in full from the online-first copy; supplement not obtained). Its model comparisons, of prediction error only, drop study history or drop difficulty and ability together; none drops ability alone, and no scheduler without it was tested.
- Duolingo's half-life model has no per-learner parameter, only per-word and per-history features, and its trials measured return the next day, not learning (Settles and Meeder 2016, read in part).

**What it means for Archē.** For H23 (prevent un-learning) and Q67, Q78: schedule review from the unit's kind and the learner's history on that unit. If a learner-level forgetting rate is kept, estimate it per kind of unit (definition, statement, proof, technique), shrunk towards the kind's average, and do not seed it from a cognitive test at entry (I). Whether any of this holds for proofs and techniques is unknown: every study here used facts, words or maps.

**Confidence.** Medium for verbal facts. Unknown for proofs.

[O, C; undergraduates (not maths: psychology), pupils, other: Duolingo users, other: adult crowd workers; H17, H22, H23, Q67, Q78, Q109; Sense 2016, Sense 2018, van der Velde 2021, 2024, Lindsey 2014, Settles–Meeder 2016]

### P5. Personalised review and cold-start estimates for facts rest on data pooled across learners; tutor routing used authored rules

**What was found.**

- The review scheduler that beat generic spacing (**P4**) was "fundamentally data driven, leveraging the large volume of quantitative data", and its authors call this leverage "critical to obtaining accurate predictions" (Lindsey et al. 2014). It used everyone's data throughout the semester, not only at the start.
- The only outcome gain from pooled starting estimates in P4 came from fact-level estimates drawn from other learners' data (van der Velde et al. 2021, Experiment 2).
- The largest cold-start evaluation used a minimum of 30 learners per fact, by design; it found no gain from more data above that minimum, and fewer were not tested. Its authors infer that "similar cold start mitigation should be possible in smaller educational settings" (van der Velde et al. 2024).
- In the same studies, a domain average, close to an authored estimate per kind of unit, did as well as the finer pooled estimates during learning in one laboratory experiment, and worse than learner and fact estimates in the large log simulation.
- Where each learner's components were unique, learner and component effects could not be separated (Beauchesne et al. 2026, the app study in **P3**).
- The tutor studies in **P2** routed on rules their authors wrote (thresholds of mastery or efficiency), not on data pooled from other learners.
- In 247 online courses with 269,169 learners, an exploratory, offline-estimated personalised policy, learned from year-one data, would have given 13.38% completion in year two, against 12.81% with no intervention and 13.08% with random assignment, not a significant gain. A benefit earlier found for "committed" learners did not replicate (3.9 points, then 0.19 and −0.23) (Kizilcec et al. 2020, read in part). The interventions were motivational prompts, not teaching choices; this shows pooled data at scale was not enough for that targeting.

**What it means for Archē.** For Q109: authored rules plus each learner's own record (option a) have controlled precedents in tutor routing (**P2**), and a set-level average did as well as pooled per-fact estimates in one laboratory study of facts. Review scheduling and per-unit starting estimates are where pooling has the clearest evidence, and where few learners per unit would bind most. On proposal P1: the pooled models here compute, for every learner, parameters normed against a population (ability, forgetting speed, rate); so would **P3**'s speed factor and **P4**'s learner-level forgetting rate. None needs to show any learner a rank. The ruling for the owner is whether proposal P1 forbids computing a normed parameter, or only showing one (I).

**Confidence.** Medium that review scheduling and cold start depend on pooled data; low on how much the authored fallback costs; nothing on Archē-scale numbers or on proofs.

[O, C, I; pupils, undergraduates (not maths), other: adult crowd workers, other: Duolingo users, other: adult online learners (MOOCs); H16, H22, H23, proposal P1, proposal P7, Q77, Q109; Lindsey 2014, van der Velde 2021, 2024, Beauchesne 2026, Kizilcec 2020; P2's tutor studies]

### P6. Prover habits are observed within courses, but none is shown stable across areas of mathematics, and no typology was tested as a rule for teaching

**What was found.**

- *Habits observed.* In a US transition-to-proof course, of 11 interviewed students six used examples across tasks, four never referred to an example, and one was mixed (Alcock and Weber 2010, read in part). In first-year real analysis at Warwick, some students "give meaning" to definitions from earlier images and others "extract meaning" by formal deduction; "both routes may be successful or unsuccessful" (Pinto and Tall 1999, read in full; three and three of eleven interviewed seven times over 20 weeks, by a later account). Eighteen first-year real-analysis students interviewed five times in one term were, "with a small number of notable exceptions ... reliably either visual or nonvisual in their reasoning"; a redesigned course "did not alter the students' predispositions" though they acquired "at least some of the habits of logical and formal understanding" (Alcock 2001, the thesis behind Alcock and Simpson 2004 and 2005, read in part; the journal papers themselves were not obtained). At graduate and research level the evidence is two doctoral students in one interview each (one considered 28 examples over seven conjectures, another 9; Alcock and Inglis 2008, read in part) and mathematicians' self-reports (Burton 1999 and 2004, abstract and accounts only; Hadamard 1945, known only from accounts), which **P8** shows can be wrong.
- *Kinds of proof attempt.* Among six real-analysis undergraduates, 17 of 120 proof attempts were semantic (built on intuitive representations), against 48 procedural and 28 syntactic; among eight algebra students, none of 56 (Weber 2004, read in part). These are frequencies of proof attempts, not evidence of habits in persons.
- *Not shown stable across areas.* One advanced student would have been labelled syntactic from linear algebra tasks and semantic from calculus tasks; the authors question "the stability of classifications made by previous researchers on the basis of students' performance in a small number of tasks in a single mathematical domain" (Mejía-Ramos, Weber and Fuller 2015, read in part). In 130 adults retested after an average of 45 weeks, imagery-style questionnaire scores were stable (r = .82 spatial, .72 object); 56% kept the same type label, against a chance level of 35%, with only five switching between the two visualiser types and most changes involving cut-off categories; a strategy score from re-solving the same mathematics problems had r = .28, which the authors put down to repetition (Chabris et al., preprint 2017, read in part). Whether reasoning strategy is "consistent ... across long periods of time remains an open empirical question" (Alcock and Inglis 2008). The transition-course authors list "one success early on" as one conceivable origin of a habit and say they cannot tell.
- *No routing test.* No study found tests a prover typology (semantic or syntactic, visual or non-visual, giving or extracting meaning) as a rule for teaching in university mathematics. Pinto and Tall alone suggest that "it may not always be possible to deal with different student approaches within a single teaching method". The others recommend teaching everyone the link between examples and formal argument and prompting the move each student does not make: "almost everyone would benefit from learning the skills of the opposite group" (Alcock 2001; Alcock and Weber 2010). Later Alcock and Simpson wrote that they use both kinds of strategy in lectures, but "for every student who says 'oh, I understand it now!' there is another who claims an aversion to any kind of diagram" (Alcock and Simpson 2009, read in part). At school level, the best teachers for visualisers were judged to be those who used pictures but "stressed abstraction and generalisation" (Presmeg 1986, read in full; 54 visualisers, no non-visual group).
- *Visual style outside proof.* In a one-hour biology lesson with 197 students, visual cognitive style went with better learning from static pictures with written text and worse from animation with written text, a crossing pattern resting on a three-way interaction at p = .049, with no simple-slope tests (Koć-Januchta et al. 2019, abstract only; the thesis-chapter version read in full). An earlier study by the same group found an ordinal pattern (Höffler, Prechtl and Nerdel 2010, abstract and a later account). Their review reports weak support for matching from Massa and Mayer, one crossover (Riding and Douglas 1993: visualisers better with text plus pictures, verbalisers with text plus text) and one ordinal effect (Plass et al. 1998), none replicated or in mathematics (Höffler et al. 2017, read in part).
- *Imagery.* People without voluntary visual imagery (aphantasia) were more often in computing, mathematics and science jobs than people with very vivid imagery (20.8% against 11.5%; Zeman et al. 2020, read in part from the preprint). The sample was self-selected, the category includes social science, the comparison is with the vivid-imagery group only, and the difference did not hold within either sex analysed alone. Aphantasia did not lower mental rotation scores (Crowder 2018, abstract only). In 450 undergraduates imagery vividness did not predict study approach or teaching preferred; aphantasic students relied on external representations, including diagrams, and found text that asks them to picture something harder (Cavazos et al. 2025, read in part; the last point from 14 interviews). No study tests whether vividness changes which explanation helps.
- *Autism.* Diagnoses were about seven times more frequent among Cambridge mathematics undergraduates than controls (1.85% against 0.24%; Baron-Cohen et al. 2007, abstract only). Nothing ties this to a teaching choice.

**What it means for Archē.** For Q29, Q128 and H20: a "leaning" is real enough to watch, but should be computed from free choices within one area and over a recent window, not stored as a type. No declared or questionnaire style should be held as a global trait, and no health or imagery datum is justified by this evidence. Learners without visual imagery are not shown to struggle with a displayed picture; the risk the evidence points to is text that asks the reader to picture something, which suggests pairing such text with a picture or a verbal alternative (I, untested). Readers who cannot see a picture at all are an accessibility matter (section 6).

**Confidence.** Medium that habits exist within courses and that no typology is tested as a teaching rule. Low on stability across areas and years: one counter-case, one adult questionnaire study, and no study of provers beyond one course or term.

[O, T, C; undergraduates (maths), graduate students (maths), mathematicians, pupils, undergraduates (not maths: biology), other: adult online participants, other: self-selected adults (imagery); H5, H20, H22, Q29, Q41, Q128; Alcock 2001, Alcock–Simpson 2004, 2005, 2009, Alcock–Weber 2010, Pinto–Tall 1999, 2002, Weber 2004, Alcock–Inglis 2008, Burton 1999, 2004, Mejía-Ramos 2015, Chabris 2017, Presmeg 1986, Koć-Januchta 2019, Höffler–Prechtl–Nerdel 2010, Höffler 2017, Zeman 2020, Crowder 2018, Cavazos 2025, Baron-Cohen 2007]

### P7. Pushing against a learner's habit was never tested; generic training in reading proofs worked, and generating examples was no better than reading them

**What was found.**

- Self-explanation training, about 20 minutes of generic instruction in explaining each line of a proof to oneself, raised proof comprehension (d = 0.95 in a laboratory study with 76 mathematics undergraduates; d = 0.41 in a lecture course of 107, 0.35 twenty days later). Its benefit did not differ detectably by year of study (p > .2, with cells of 9 to 16). It also raised readers' eye movements between lines, the pattern mathematicians show (Hodds, Alcock and Inglis 2014, read in part). All three experiments come from one group at one university, on tests with split-half reliability of .64 to .73, and no independent replication was found. The same group's earlier e-Proofs did no better than paper, and their gains decayed faster (Alcock et al. 2015, read in part).
- Generating examples of a new concept for 20 minutes, rather than reading the same examples worked out, did not improve 53 mathematics undergraduates' proofs about it (d = −0.13, 95% interval −0.66 to 0.42); both groups saw examples, and no analysis by habit was made (Iannone et al. 2011, read in part).
- Two mathematicians teaching the same transition course pushed habits in opposite directions, one away from syntax and one towards it; neither reported outcomes (Alcock 2009, read in full).
- Teaching Pólya's heuristics explicitly "generally" failed in the 1970s and 1980s; effective heuristic instruction was later designed, at substantial effort (Schoenfeld 1985), as reported by Weber 2015 (read in part).

**What it means for Archē.** For Q29: one-time generic training in explaining proofs to oneself has controlled support for undergraduates and is not keyed to any habit. Showing alternatives and prompting the move a learner does not make (to try an instance; to state the general step) is the researchers' advice (T), untested; choosing the prompt by the learner's leaning is itself a habit-keyed rule and a prototype question. Removing a preferred technique (Q29 option c) has no test. H20's "widens their repertoire" is consistent with this evidence but untested as a rule keyed to a habit.

**Confidence.** Medium for generic self-explanation training with undergraduates and short proofs (one group, classroom effect about 0.4). Low for anything keyed to a habit.

[C, O, T; undergraduates (maths), mathematicians; H19, H20, H23, Q29; Hodds 2014, Alcock 2015, Iannone 2011, Alcock 2009, Weber 2015]

### P8. What learners prefer, or believe helps them, is an unreliable guide to what does

**What was found.**

- Physics undergraduates taught actively learned more and felt they learned less than when lectured, and preferred the lecture (standardised effects −0.56 on feeling of learning, +0.46 on the test; 149 students; Deslauriers et al. 2019, read in part).
- A review of ATI studies reports that students "often report enjoying the method from which they learn the least" (Clark 1982, abstract only; the studies reviewed were not seen).
- Of older adults (mean age 77), 75% (18 of 24) judged massed study best for learning painters' styles after a test in which spacing had worked better; of young adults, 56%. In the same study's task of remembering repeated items, most young adults judged spacing correctly (59% against 16%), and older adults leaned the right way (38% against 25%) (Kornell, Castel, Eich and Bjork 2010, read in part). The illusion depends on the task.
- One mathematician's informal remark about how she reads proofs did not match her eye movements (Inglis and Alcock 2012, read in part), an anecdote about how accurately experts describe their own habits.
- No within-person test was found. In the one between-group test of matching found, 42 students learning from spoken or written text, those preferring visual text did better with it, while the others did about equally in both (Lehmann and Seufert 2020, read in part); it is small, and the authors and their abstract describe the interaction differently.

**What it means for Archē.** For Q128 (options b and c) and Q59 (option d): declared or observed preferences may decide what is offered first, as the learner's choice under H19, but should not be read as evidence of what helps, and a lesson rule should not silently follow them. For H19: none of these studies let learners choose their method, so choice of *how* is not shown harmful here; but learners' beliefs about how to study were wrong in the category task and in active-learning classes.

**Confidence.** Medium for the group-level gap between preference and benefit. Low on the individual level.

[C, C-review, O; undergraduates (not maths: physics, psychology), mathematicians, other: older adults; H19, H22, Q59, Q128; Deslauriers 2019, Clark 1982, Kornell 2010, Inglis–Alcock 2012, Lehmann–Seufert 2020]

### P9. Hours barely separate harmonious from obsessive passion; both relate to deliberate practice; no study crosses passion with a teaching choice on learning

This answers the question field I passed on: whether a platform can tell the two passions apart without a score.

**What was found.**

- *The model.* Harmonious passion is a loved activity freely fitted into a life; obsessive passion is one the person feels unable to stop. Two short questionnaire scales measure them (internal consistency .71 to .92 across four studies; Vallerand et al. 2003, read in full). Retest stability is reported in the .80s over four to six weeks (Rousseau et al. 2002, known only from Vallerand 2012) and .53 to .90 over three to twelve months (known only from Cheyroux et al. 2025).
- *Hours separate them only weakly.* Recreational cyclists who later rode through winter scored higher on obsessive passion six months before (4.47 against 2.83) but had ridden the same hours in summer (9.71 against 9.64 a week; 59 cyclists, 17 of them winter riders; Vallerand et al. 2003). Across studies, hours correlated with obsessive passion and not with harmonious (bivariate .22 against .08, a significant difference; controlling each passion for the other, .19 against .02; Curran et al. 2015 meta-analysis, 94 studies, read in part; all Curran figures here are mean weighted correlations). A correlation of about .2 is far too weak to classify one person.
- *What separates them is self-reported, or shows under cost.* Conflict with the rest of life (bivariate .32 obsessive against −.16 harmonious), rumination (.40 against .04) and dependence (.67 against .30; partial .56 against .05) (Curran et al. 2015). Riding through winter correlated .49 with obsessive passion and .04 with harmonious (Vallerand et al. 2003). Self-excluded gamblers reported higher obsessive passion, retrospectively, after excluding themselves (Vallerand et al. 2003).
- *Both go with deliberate practice.* Deliberate practice correlated .39 with harmonious and .33 with obsessive passion (bivariate; not significantly different); objective performance about .10 with each. Harmonious passion went more with mastery goals, obsessive with performance-avoidance goals (Curran et al. 2015). Almost all the evidence is cross-sectional, mostly from sport and the arts.
- *One crossing with a condition a platform controls.* In four laboratory studies, after failure information people high in obsessive passion performed better, while harmonious passion was "unaffected by success or failure information", and only when failure was framed as consequential for the self (Bélanger, Lafrenière, Vallerand and Kruglanski 2013, abstract only, found by an attacking agent). This is performance, not learning, and from one group.
- *The environment may shift the mix.* Randomised inductions of harmonious against obsessive passion changed students' reported use of learning strategies, in favour of the harmonious (a method of Bélanger and colleagues, reported by Curran et al. 2015 without this report seeing which of their 2013 papers holds this result). Autonomy over which activity and when is the proposed route to harmonious passion (Vallerand 2012, citing Mageau et al. 2009, not read). In fitness-app users, recognition features went with obsessive passion and community reciprocity with harmonious (Whelan and Clohessy 2020, abstract only; cross-sectional). One randomised trial raised harmonious work passion in nurses (El-Gazar et al. 2023, abstract only).
- No study crosses passion type with a teaching or scheduling choice and measures learning.

**What it means for Archē.** The answer to field I's question: not from hours. Persistence under adverse conditions and reactions to failure tracked obsessive passion in leisure and laboratory studies; whether anything in Archē's logs carries such a signal is untested (I). Detecting it would in any case be surveillance that proposal P1's spirit may not allow; asking, if ever, would be voluntary (I). No passion score should steer a path: there is no evidence for step 2 on learning (one performance-only crossing with failure information) and none for step 3, and a normed score would be a comparison. How Archē reports failure might interact with passion type, untested. What could matter is the learner's life over years, which is a matter of design: autonomy over what and when (H19), and no recognition, points or streaks (proposal P1), both consistent with the correlational and short experimental evidence.

**Confidence.** Medium that hours cannot classify a learner and that no routing evidence exists. Low to medium on the design evidence.

[O (cross-sectional and prospective), C-review of correlational studies, C (laboratory inductions and one trial, abstracts and accounts); other: adults in leisure activities (cyclists, gamblers), undergraduates (not maths), other: nurses, other: fitness-app users; H13, H19, H22, proposal P1, proposal P7, Q81; Vallerand 2003, 2012, Curran 2015, Bélanger 2013, Cheyroux 2025, Whelan–Clohessy 2020, El-Gazar 2023]

### P10. Personality and curiosity predict grades; one unreplicated crossover with learner control; age does not reverse spacing

**What was found.**

- *Predictors.* Conscientiousness relates to academic performance, mostly grades (d = .46), openness weakly (d = .24) (Poropat 2009 meta-analysis, read in part); need for cognition r = .20 (Liu and Nesbit 2024, abstract only); curiosity is called a "third pillar" beside intelligence and effort (von Stumm et al. 2011, abstract only). For adults learning a new domain on their own, prior knowledge and crystallised ability predicted what they learned (Beier and Ackerman 2005; Ackerman and Beier 2006, abstracts only; adults aged 18 to 69). Ackerman holds that for adults "the content of the intellect is at least as important as the processes of intellect" (Ackerman 1996, read in full).
- *Interactions in adult training.* Trainees higher in openness and extraversion did better with more learner control, and those lower did better with less, a crossover (Orvis et al. 2011, abstract only). More open and abler trainees benefited more from being encouraged to make errors (Gully et al. 2002, abstract only; form not stated). A later thesis tested personality-by-training interactions in the same paradigm with 181 undergraduates, found none, and calls such interactions "elusive" (Kalinoski 2009, read in part).
- *Intention.* Learners in online courses who enrolled "for fun and challenge" did more of the work (Kizilcec and Schneider 2015, read in part; 71,475 learners), but targeting by stated intention did not pay (**P5**).
- *Age.* Spacing helped older adults too, with no detected age difference (Kornell et al. 2010; 48 older adults, mean age 77, most college-educated). Within a session, older adults showed a larger benefit from longer gaps between repetitions on recall conditional on earlier success, and repeated massed testing helped only the young (Maddox and Balota 2015, read in part; word pairs). Knowledge-based learning holds up with age (Beier and Ackerman 2005, abstract only).
- *Anxiety.* The few mathematics-anxiety interactions found are in children (timed against untimed testing) or in one 80-person session in which expressive writing before a test narrowed the gap between anxious and calm students (Park, Ramirez and Beilock 2014, abstract only). The older line crossing trait anxiety with teacher-centred against student-centred college teaching (Dowaliby and Schumer 1973) was not searched; one later study found no interaction (both known from an attacking agent's search).

**What it means for Archē.** These traits predict who does better, not which teaching works, apart from one unreplicated crossover and one interaction of unstated form (Gully). If the openness-by-learner-control crossover holds, it bears on how much a computed default imposes (H14, H19, Q51): some learners may do better with less control. H19 already offers control beside a default; nothing shows that open learners take more control when offered. No age-based route is supported; that older learners should not get shorter review gaps is an extrapolation from within-session lags (I). Anxiety bears on everyday untimed study barely, but the expressive-writing result might bear on how an entrance examination is framed (untested).

**Confidence.** Medium that main effects dominate. Low on the adult-training interactions (abstracts only, short tasks, one non-replication).

[C-review of correlational studies, C, O, T; undergraduates and other students (mixed), other: adult trainees, other: adults aged 18 to 69, other: adult online learners, other: older adults; H14, H19, H22, H23, Q51, Q128; Poropat 2009, Liu–Nesbit 2024, von Stumm 2011, Beier–Ackerman 2005, Ackerman–Beier 2006, Ackerman 1996, Orvis 2011, Gully 2002, Kalinoski 2009, Kizilcec–Schneider 2015, Kornell 2010, Maddox–Balota 2015, Caviola 2017, Park–Ramirez–Beilock 2014, Dowaliby–Schumer 1973]

### P11. "Proof experience" can be treated as knowledge read from work; whether stated warrants hinder strong readers is untested, and the nearest evidence is mixed

**What was found.**

- Mathematicians moved their eyes between lines of a proof more than first-year students (23% against 18% of movements, d = 0.82). On one proof whose steps the authors classified, mathematicians sought warrants more where one was needed (14.9 more sequences against 5.0) (Inglis and Alcock 2012, read in part; 12 mathematicians, 18 undergraduates). These are group differences, confounded with selection, not a measure of one person.
- Discussing proof validation, the same authors suggest that "one might even expect" that "a level of detail that would be helpful for less successful students may be distracting and disruptive for more successful students", and call for research. Among the 50 works citing them that mention warrants, no title reads as a test of this (search snippet only, titles scanned).
- The nearest tests point both ways. In supporting mathematical argumentation for 101 beginning teacher students, heuristic worked examples and collaboration scripts helped those with higher prior achievement more (Kollar et al. 2014, abstract only, found by an attacking agent), the opposite of the predicted reversal; a follow-up reports a working-memory moderation (Schwaighofer et al. 2017, title only). In expository text, low-knowledge readers gained from more coherent text and high-knowledge readers from less (McNamara et al. 1996), but skilled comprehenders with high knowledge gained from coherent text (O'Reilly and McNamara 2007), and a 2025 attempt to extend the effect to program code failed (all abstracts only, found by an attacking agent).
- Self-explanation training moved undergraduates' reading towards the mathematicians' pattern (**P7**), so the reading pattern is trainable.
- Studying advanced mathematics at school went with changes in conditional reasoning, towards a non-normative "defective conditional" reading, while need for cognition did not change (Attridge and Inglis 2013, read in part; 124 pupils aged 15 and over). Undergraduates' conditional reasoning did not change over a year of university mathematics (Inglis and Simpson, known from that paper's account).
- The only reliability figures found for a proof-comprehension test are split-half .64 to .73 (Hodds et al. 2014), test-level, not a per-person measure of experience.

**What it means for Archē.** For Q41 and Q140: treating proof experience as knowledge of proof techniques and reading moves, read from work, as H22 proposes, rather than as a gate or a trait, is this report's inference (I). How many warrants an explanation states could follow it once a prototype tests the reversal; the prototype should also record a reading-skill measure, since in text a reading skill other than knowledge changed the effect. This agrees with field O's answer to Q41.

**Confidence.** Medium that proof experience can be treated as knowledge read from work (inference). Low on the warrant reversal.

[O, C, T, I; undergraduates (maths), mathematicians, pupils, other: beginning teacher students, undergraduates (not maths: text comprehension); H12, H15, H22, H23, Q41, Q140; Inglis–Alcock 2012, Kollar 2014, Schwaighofer 2017, McNamara 1996, O'Reilly–McNamara 2007, Hodds 2014, Attridge–Inglis 2013]

## 3. Where field P meets field O

Field O asks how steeply a learner should climb from examples to general statements. If profiles mattered, the steepness might have no single answer. Five points.

1. **Present knowledge is the learner variable with the most direct evidence for adjusting help** (field O, O6; field A, A7; **P2**). That it also sets the climb from examples is an analogy, held with low confidence by field O, and field P adds no direct test of the order of instances and statements crossed with knowledge.
2. **Field O's lead, Siler and Willows (2014), could not be obtained, not even its abstract** (flagged in section 8). Four works that cite it say only that a lesson on modular arithmetic with concrete but relevant details gave better performance, or "greater generalization", than an abstract one. None of them names the individual difference the study examined, so this report states no trait or interaction for it.
3. **Field O's lead on Hyperproof was read in part** (**P1**). The interaction with diagrammatic against sentential logic teaching rests on one quasi-experiment with 35 completers and a same-group study of 17 that measured errors while learning; its authors chose to widen every student's repertoire rather than route.
4. **Field O asked whether an adult's habitual route (example-led or definition-led) predicts which presentation helps them.** In laboratory category learning it does, in part: a rule-seeking or example-memorising orientation, whether chosen by the learner or instructed, crossed with blocked against interleaved examples in two lines of work, on artificial categories, each group's advantage on a different measure (**P1**). The orientation can be flipped by a prompt. One marginal interaction of locus of control with rule-first against example-first college mathematics is reported, and one null test of a "sensing" or "intuitive" style (known from field O). Among provers, habits are observed within courses but not shown stable across areas, and no typology was tested as a rule (**P6**). So whether a learner's orientation should change the order of instances and statements is untested in proof, crossed in laboratory categories, and worth a prototype test (section 6).
5. **Field O asked whether proof experience should set how many warrants an explanation states.** It can be treated as knowledge read from work (**P11**); the predicted reversal is untested in proof, and the nearest evidence, in argumentation support and in expository text, is mixed.

What follows for the two reports together: a single default climb, with help adjusted by present knowledge (setting the climb itself by knowledge is an analogy), with every learner prompted to connect instance and statement (field O, O2 and O9), is the best-supported design today; separate routes by type are untested in proof rather than refuted, and the orientation crossing makes them the one individual-difference question worth testing on Archē (I).

[C, O, I; see P1, P2, P6, P7, P11; Herzog–Goldwater 2025, Little–Nepangue 2025, Little–Nepangue–Longares 2025, Goldwater 2018; H14, H16, H20, H22, Q55, Q128]

## 4. What the findings say about each hypothesis

Each row cites the findings whose brackets name the hypothesis.

| Hypothesis | Verdict from this field | Findings |
|---|---|---|
| H5 many explanations, each with prerequisites | Touches: explanations that ask the reader to imagine could carry a picture or a verbal alternative (inference, untested) | P6 |
| H12 start where proofs begin | Touches: proof experience can be treated as knowledge, not a threshold trait (inference) | P11 |
| H13 nothing completed | Touches: time to mastery differs between learners (P3); no lock-step | P3, P9 |
| H14 any unit at any time | Consistent; one unreplicated crossover (openness × learner control) bears on how much a default imposes | P10 |
| H15 unlock when intelligible and a proof in reach | Touches: what is within reach depends on present knowledge, read from work | P11 |
| H16 computed curricula | Consistent where computed from present knowledge (step-level evidence only); nothing supports computing from a trait | P1, P2, P3, P5 |
| H17 thicken before extend | Touches: review by unit kind; support thins with knowledge | P2, P4 |
| H19 learner chooses | Sharpened, not refuted: learners' beliefs about how to study are unreliable; one unreplicated crossover suggests less control suits some | P3, P7, P8, P9, P10 |
| H20 notices what the learner leans on and widens | Consistent, untested as a rule keyed to a habit; a leaning must be read per area and period | P6, P7 |
| H22 profile of present knowledge | **Premise supported**: present knowledge is the learner variable with the most direct routing evidence (P1, P2), though from pupils and procedures. The clauses on stated confidence, the self-reported start and faithfulness are not tested here, and calibrated confidence may need pooled data Archē may lack (I, from P5; Q77). **Against** adding declared learning styles (tested and failed). **Not supported** (untested at adequate power): measured cognitive traits, imagery, passion or health data as routing keys, and an entrance examination of traits. Learner-level rates read from work (speed, forgetting per kind of unit) are an extension of "present knowledge" for the owner to rule on | P1, P2, P3, P4, P5, P6, P8, P9, P10, P11 |
| H23 one engine reads the profile | Consistent; review should key on unit kind and history. The engine's priority order is not tested | P1, P2, P3, P4, P5, P7, P10, P11 |
| Proposal P1 no comparison | Open: pooled models compute normed learner parameters, which are comparisons by construction, but need show none; whether proposal P1 forbids computing one or only showing one is the owner's ruling | P5, P9 |
| Proposal P2 profile from ordinary work | Consistent in part: the variables with evidence can be read from work; but the knowledge probes with evidence are explicit short tests (P2), the tension Q78 raises | P2 |
| Proposal P5 computed lesson | Supported in direction by knowledge-based routing, against no adaptation; a good fixed sequence may do nearly as well | P2 |
| Proposal P7 hours out of daily view | Touches: hours differ a lot by starting knowledge; whether as much by speed is unsettled | P3, P5, P9 |

## 5. The case study's questions

None of the nine questions routed to field P blocks the design. Three blocking questions routed elsewhere are touched.

| Question | Verdict | Evidence |
|---|---|---|
| Q29 What is "leaning on" a technique; push against it? | Answers in part | A leaning is observable within a course but not shown stable across areas; compute it within one area and a window (P6). Pushing against a habit was never tested. Generic proof-reading (self-explanation) training has controlled support; prompting the move a learner does not make is researchers' advice, untested; one generic example-generation task showed no benefit; removing the preferred technique (option c) is untested (P7). |
| Q41 Non-logical prerequisites: gates, advice or profile? | Answers in part | Treating proof experience as knowledge read from work, not a gate or a trait, is this report's inference (I, P11); no trait passes the test (P1). Agrees with field O. |
| Q46 Where do estimated hours come from? | Touches (option d only) | Not from a per-learner speed trait at the start: starting differences are large and speed differences unsettled (P3). Before any data, units' rates per opportunity are authors' guesses; a speed estimated from logs is confounded with persistence. Minutes per opportunity for proofs: no evidence. |
| Q55 Concrete before general, and does it differ between learners? | Answers in part (the "between learners" half) | By knowledge: only by analogy from help. By orientation: crossed with example order in laboratory categories, untested in proof (P1, section 3). The order itself is field O's. |
| Q59 Which explanation first; for a reader with no profile? | Touches | Choose by knowledge; with no profile, the more guided one (field A, A7); learners' picks are an unreliable guide (P8). |
| Q67 Repeats and spacing of technique practice | Touches | Spacing by unit kind and history (P4); no detected age difference in spacing (P10). No evidence on repeat counts. |
| Q109 Enough learners per unit? Pooling a comparison? | Answers in part | Review scheduling and cold start rest on pooled data, with a design minimum of 30 learners per fact, no gain above it, and fewer not tested; the authors infer smaller settings are feasible. Tutor routing used authored rules, and a set-level average matched pooled estimates in one laboratory study but did worse in a large log simulation (option a has precedents). Targeting of motivational prompts failed even at 269,169 learners. Pooled models compute normed parameters, comparisons by construction; whether proposal P1 forbids computing them or only showing them is the owner's ruling (P5). |
| Q128 May the profile hold more than knowledge? | Answers in part (most directly) | Knowledge only, for steering teaching (option a), is the best supported; declared preferences may set what is offered, not how (option b, P8); observed preferences may be watched per area and window, with no use for choosing teaching shown (option c, P6, P8); a measured cognitive profile (option d) has no support (P1, P10), and a normed one is a comparison. |
| Q140 Explanation before or after proof; computed per learner? | Touches | "Computed per learner" has support only where it means fading support by knowledge (P2); warrant density by experience untested, with mixed nearest evidence (P11). |
| Q44 (blocking) Which proof first? | Touches | The rule should read knowledge, not a trait (P1). |
| Q77 (blocking) What is "stated confidence"? | Touches | Calibrated probabilities likely need pooled data, as the evidenced estimates in P5 did (I). |
| Q78 (blocking) Review: explicit or implicit? | Touches | Review timing should key on unit kind and history; nothing on proofs (P4). The knowledge probes with evidence are explicit tests (P2). |

## 6. What was left out, and follow-ups

**Left out.**

- Disability and accessibility (dyscalculia, dyslexia, blind and low-vision readers, screen readers for mathematics). These are not only format: an explanation that exists only as a picture is out of reach for a blind reader, which changes the computed path (H5, H15). They need their own design question.
- Differences in metacognitive calibration: how well a learner judges what they know. This bears on H22's start from what the learner reports and on H19; routed to field G.
- The spread of mathematical aptitude within Archē's self-selected audience, which may make defaults "suited to the weaker learner" fit badly. The study of mathematically precocious adolescents (Park, Lubinski and Benbow 2013, read in part) was read and not used; routed to a field P follow-up.
- Adult self-directed learners as a population (Candy 1991, not read): the adult evidence here is from trainees, online-course users and crowd workers; routed to field I or a field P follow-up.
- Giftedness beyond acceleration, sleep and time of day, the neuroscience of individual differences, ageing beyond spacing (set aside by the scouting report), personality-matched feedback and tone, emotions beyond anxiety, and the trait-anxiety teaching line.
- Non-English literature, and books (Cronbach and Snow 1977; Krutetskii 1976; Hadamard 1945; Burton 2004; Candy 1991).

**Follow-ups proposed.**

1. **A prototype experiment, with consent, crossing an observed orientation with order** (example-led against definition-led learners; instance first against statement first; blocked against interleaved examples), on proofs, over weeks. The laboratory crossings in **P1** make this the individual-difference question most worth testing.
2. **A prototype test of the warrant reversal** (**P11**): the same proof with full and sparse warrants, read by learners whose records differ, with a reading-skill measure.
3. **To field G:** how few observations a learner parameter needs before it helps, how a speed estimate can be freed of the stopping confound (**P3**), and metacognitive calibration of self-reported knowledge.
4. **To field A:** whether forgetting rates differ by kind of mathematical unit (definition, statement, proof, technique) (**P4**).
5. **To the synthesis and the owner:** the ruling on whether proposal P1 forbids computing normed learner parameters or only showing them (**P5**).
6. **A second-wave design question on accessibility** (left out above).
7. **To field I:** passion is a design matter, not a profile field; how failure is reported might interact with passion type (**P9**).
8. **A field P follow-up on the fixed audience:** aptitude spread and self-directed adult learners (left out above).

## 7. Objections and answers

### 7.1 How the attack was run

Five agents that had not written the draft were each given the whole report, the vision statement, the downloaded source texts and the task of showing their assigned parts wrong, overstated or unsupported: A1 findings P1 and P2; A2 P3, P4 and P5; A3 P6, P7 and P11; A4 P8, P9 and P10; A5 the summary and sections 1, 3, 4, 5 and 6. They were given the report and the sources, not the writer's reasons. Each had to record, for every target, what it tried and could not break. They raised 70 objections, 21 of them major. Every one is answered below; 68 were accepted and corrected, 2 partly accepted. "Where" names the place the correction appears.

### 7.2 Every objection and its answer

| ID | Target | Sev. | Objection | Answer | Where |
|---|---|---|---|---|---|
| A1.1 | P1 | major | The Edinburgh group calls its syllogism study a replication of the Hyperproof crossover; the draft described it as "the same subscale crossing" yet headlined "no replicated crossover". | Accepted. The claim is now stated, with why it is not counted: same group, errors while learning (no learning test), ordinal on each measure, 17 students, six groupings. Headline now "no independently replicated crossover on learning outcomes". | P1 headline and "one line close to proof"; summary 1 |
| A1.2 | P2 | major | Against a fixed sequence there is one win, one null, one tie, one untested; the headline "beat fixed sequences" overstates. | Accepted. Headline and confidence split: medium against no adaptation, low against a good fixed sequence. | P2 headline, means, confidence; summary 2 |
| A1.3 | Sec. 4 H22 | major | "Against" adding cognitive traits asserts a null the report says it does not have. | Accepted. "Against" kept only for declared learning styles; "not supported (untested at adequate power)" for measured traits, imagery, passion and health data. | Section 4 H22 row |
| A1.4 | P1 Fuchs | minor | Both supplements beat control; the moderation is on one outcome in about 163 children; 0.61 is an illustrative estimate outside the significance region; it contradicted the group's earlier trial. | Accepted. | P1 "best crossover" |
| A1.5 | P1 Edelsbrunner | minor | "The 2025 verdict" over-reads one hedged sentence; the paper argues interactions are missed, and its own data showed reasoning ability as moderator. | Accepted; the reasoning-ability result was confirmed in the downloaded text. | P1 second bullet |
| A1.6 | P1 means | minor | The "default for the weaker learner" rule ignores enhancer patterns; spatial evidence is mixed; Swanson 2015 and a 2025 trial omitted. | Accepted. Rule restated (also in 1.3 step 2); spatial evidence called mixed; both studies added as abstracts found by an attacker. | 1.3 step 2; P1 "other traits" and means |
| A1.7 | P2 | minor | Two routing studies used performance over self-rated effort, not knowledge alone; affect-sensitive tutoring routes on a state. | Accepted. "The one variable" became "the variable with the most direct evidence"; the self-rating and the affect line are stated. | P2 bullets and means |
| A1.8 | P2 | minor | Kalyuga 2007's pages report further adaptive wins (kinematics, air-traffic control, 0.58) and an equal learner-controlled procedure; Connor 2011 is year-long. | Partly accepted. Added as accounts and abstract; they support the direction against no adaptation, not against a fixed sequence, so confidence is unchanged. | P2 bullets |
| A1.9 | P1 Kowollik | minor | Crystallised-ability crossovers and Whitener 1989 (high achievers gained more from support) in a source the report read. | Accepted. Section 1.3 now counts crystallised ability and prior achievement as knowledge; Whitener added as contrary and outweighed. | 1.3; P1 "adult training" |
| A1.10 | P2 acceleration | minor | "Placement by attainment, so routing on knowledge" is inference; ability is also a criterion. | Accepted; labelled (I), weak support. | P2 acceleration bullet |
| A2.1 | P3 | major | The "far more in start than speed" comparison does not survive the reanalysis; summary and tables claim more than the body. | Accepted. Headline now "differ a lot in where they start; speed differences unsettled"; summary, section 4 and Q46 aligned. | P3 headline; summary 3; section 4 proposal P7; Q46 |
| A2.2 | P3 Yudelson | major | Yudelson found individualising speed helped and starting knowledge did not, against the headline; the smallest gain was quoted. | Accepted. Both datasets' figures and the opposite direction now stated. | P3 fourth bullet |
| A2.3 | P3 | minor | The two replications use the same model on the same kind of data and fall under the reanalysis's concern. | Accepted. | P3 second and third bullets |
| A2.4 | P3 | minor | +118% covers 20 datasets, +233% 9; some datasets' rate spread rivals the component spread. | Accepted. | P3 third bullet |
| A2.5 | P3 means | minor | The hours sentences are inference, unlabelled; the formula should be a gap divided by a rate. | Accepted. Both labelled (I); formula restated; wide unit rates noted. | P3 means; summary ideas |
| A2.6 | Summary, H22 | minor | A per-learner multiplier is a speed trait, which the summary rules out; learner-level rates are not plainly "present knowledge". | Accepted. Summary reworded; section 4 calls learner-level rates read from work an extension for the owner to rule on. | Summary 3; section 4 H22 |
| A2.7 | P3 inference | minor | Moving a speed factor "only slowly" has its own costs (over- and under-practice); equal-rate models err systematically. | Partly accepted. The trade-off is stated ("as fast as its uncertainty allows") and Eglington and Pavlik 2022 added as an abstract; Doroudi 2019 remains abstract-only and unused. | P3 bullets and means |
| A2.8 | P4 | major | "Stable only within one kind of material" overstates; cross-material correlations are all significant and moderate; learner-level beat domain-level. | Accepted. Headline and recommendation changed to a learner factor shrunk towards the kind's average. | P4 headline, bullets, means; summary 4 |
| A2.9 | P4, P5 | major | Van der Velde 2021 Experiment 2 found a delayed-test gain from fact-level pooled estimates; the draft said no condition moved the delayed test. | Accepted. Both experiments now reported; cited in P5. | P4 third bullet; P5 |
| A2.10 | P5 | major | Tutor routing (P2) used authored rules; a domain average did as well in one study; "untested" is too strong. | Accepted. Headline narrowed to review and cold start; fallback "partly tested for facts". | P5 headline, bullets, means; Q109 |
| A2.11 | P5, proposal P1 | major | Pooled models compute normed learner parameters, so by the report's own test they compare; so would P3's and P4's learner factors. | Accepted. The ruling is restated as computing against showing. | P5 means; section 4 proposal P1; summary 5 and ideas |
| A2.12 | P5 Kizilcec | minor | The policy was an offline estimate; the Q109 row drops "motivational prompts". | Accepted. | P5 last bullet; Q109 |
| A2.13 | P4 Lindsey | minor | The main text drops history, or difficulty and ability together, not "one ablation". | Accepted. | P4 Lindsey bullet |
| A2.14 | P4 Sense | minor | Flags omitted; ceiling effects and fixed order may inflate within-vocabulary stability. | Accepted. | P4 first bullet |
| A2.15 | Q109 | minor | 30 was a design minimum, not a tested floor. | Accepted. | P5; Q109 |
| A3.1 | P7 | major | Iannone 2011 compared generating with reading the same examples, not a push towards examples with none. | Accepted. Headline and bullet reworded. | P7 headline and bullet |
| A3.2 | P7 → summary, sec. 3, Q29 | major | "Prompting the unused move" is untested advice, and choosing it by habit is a habit-keyed rule; the summary made it the action. | Accepted. Summary action is generic self-explanation training; prompts keyed to a leaning are a prototype question. | Summary 7; P7 means; section 3; Q29 |
| A3.3 | P6 imagery, H5 | major | Aphantasia is no inner imagery, not inability to see a displayed picture; the sources point to text that asks the reader to imagine. | Accepted. Inference restated; H5 downgraded to "touches"; blind readers moved to accessibility. | P6 imagery and means; section 4 H5; summary ideas; section 6 |
| A3.4 | P6 Chabris | minor | 56% is against 35% chance; few real switches; r = .28 is attributed to repetition; 45 weeks is a mean. | Accepted. | P6 "not shown stable" |
| A3.5 | P6 Alcock–Weber | minor | The 11 were all interviewees, not "successful" students; "one success early on" is one conceivable origin. | Accepted. | P6 first and third bullets |
| A3.6 | P6 Weber 2004 | minor | 120 attempts were from six students; counts are per attempt, not habits; algebra had no semantic attempts. | Accepted; moved under its own heading. | P6 "kinds of proof attempt" |
| A3.7 | P6 Höffler 2017 | minor | The review reports a crossover (Riding and Douglas) and an ordinal effect (Plass), not "unsupported". | Accepted; also added to P1's list. | P6 visual style; P1 other traits |
| A3.8 | P6 Zeman | minor | The occupation difference did not hold within either sex; the category includes social science; the comparison is with vivid imagers only. | Accepted. | P6 imagery |
| A3.9 | P6 | minor | "Real at every level" rests on two doctoral cases and self-report at the top; "no longitudinal study" ignores term-long studies. | Accepted. | P6 headline, first bullet, confidence; summary 6 |
| A3.10 | P11 | minor | Kollar 2014 found argumentation support helped higher achievers more, opposite to the predicted reversal; Schwaighofer 2017 reports a working-memory moderation. | Accepted; Schwaighofer 2017 flagged FETCH. | P11 third bullet; section 8 |
| A3.11 | P11 Inglis–Alcock | minor | The reversal was a possibility ("one might even expect") in proof validation; the warrant figure is from one proof. | Accepted. | P11 first and second bullets |
| A3.12 | P11 | minor | The headline is inference; training shows the pattern is trainable, not learned from experience; the defective-conditional direction and a university null are omitted. | Accepted. | P11 headline, bullets, bracket |
| A3.13 | P11 confidence | minor | Summary "low" against body "low to medium". | Accepted; aligned and split. | Summary 11; P11 confidence |
| A3.14 | P7 Pólya | minor | Weber also notes heuristic instruction was later made to work (Schoenfeld). | Accepted. | P7 last bullet |
| A3.15 | P7 confidence | minor | One group, one university, classroom effect about 0.4, no replication; e-Proofs decayed. | Accepted. | P7 first bullet and confidence |
| A4.1 | P9, H22 | major | "Do not change which teaching works" states an untested interaction as a null. | Accepted. | P9 headline and means; summary 9; section 4 H22 |
| A4.2 | P9 | major | Bélanger et al. 2013 cross passion with failure information over four studies; "no study crosses" is false. | Accepted; added as an abstract found by an attacker; the claim now reads "with a teaching choice and measures learning". | P9 bullets; section 8 |
| A4.3 | P9 hours | minor | Hours do separate the passions at group level (significant difference; partial .19 against .02); figures should be labelled bivariate. | Accepted. Headline now "barely separate"; the point is that .2 cannot classify a person. | P9 headline and bullet |
| A4.4 | P9 answer to field I | major | Only hours were tested; "logs would not reveal it" is unlabelled inference; persistence under cost (r = .49) and failure reactions are other signatures. | Accepted. The answer is now "not from hours"; other signatures stated; log detection marked untested (I). | P9 means |
| A4.5 | P9 environment | minor | Curran reports randomised passion inductions that changed learning strategies. | Accepted; design confidence raised to low to medium. | P9 bullet and confidence |
| A4.6 | P9 gamblers | minor | Their passion scores were retrospective, after self-exclusion. | Accepted. | P9 third bullet |
| A4.7 | P10 | minor | The headline "not shown" contradicts the body's crossover; Poropat measures grades, not learning. | Accepted. | P10 headline; summary 10 |
| A4.8 | P10 Kalinoski | minor | The thesis tested and found no interaction; the analysed sample was 181, not 218. | Accepted; 181 confirmed in the downloaded text. | P10; section 8.5 |
| A4.9 | P10 age | minor | "As much as" rests on a non-significant interaction; the longer gaps were within-session lags; the review-gap advice extrapolates. | Accepted; marked (I). | P10 age bullet and means |
| A4.10 | P10 anxiety | minor | Archē has an entrance examination; the trait-anxiety teaching line was not searched. | Accepted. | P10 anxiety bullet and means; section 6 |
| A4.11 | P8 Clark | minor | The report cannot say from abstracts what the papers name; the quoted wording is not in the 1982 abstract; kind should be C-review. | Accepted; the 1982 abstract's wording is used. | P8 second bullet and bracket; P1 |
| A4.12 | P8 Kornell | minor | Only the induction task is reported; in the repetition task most young adults judged spacing correctly. | Accepted. | P8 third bullet |
| A4.13 | P8 | minor | "No study tested" contradicts the Lehmann–Seufert study just described. | Accepted: "no within-person test". | P8 fifth bullet |
| A4.14 | P8, H19 | minor | No P8 source let learners choose how to study; "choice of how can be harmful" is not shown. | Accepted. | P8 means; section 4 H19 |
| A4.15 | P8 Inglis–Alcock | minor | One informal remark by one mathematician. | Accepted; marked as an anecdote about introspection. | P8 fourth bullet |
| A5.1 | Sec. 3, Q55 | major | Self-reported orientation does cross with example sequence (Little, Nepangue and Longares 2025; Goldwater 2018), and the instructed crossing replicated; "no study crosses the measured tendency" is wrong. | Accepted; the source passage was confirmed. P1 now names the orientation as the nearest candidate; section 3 and Q55 say "untested in proof; crossed in laboratory categories"; follow-up 1 strengthened. | P1; section 3 point 4; Q55; summary; section 6 |
| A5.2 | Sec. 3, summary, Q55 | major | No study shows knowledge sets the climb from examples; field O held that analogy at low confidence. | Accepted. | Section 3 point 1; summary "Where O meets P"; Q55 |
| A5.3 | Sec. 4 H22 | major | "Supported as written" claims the untested clauses (stated confidence, faithfulness); P5 cuts against calibrated confidence; P5, P8, P11 missing. | Accepted. Now "premise supported", with the untested clauses named. | Section 4 H22 |
| A5.4 | H5, sec. 6 | major | The non-pictorial-route inference uses the wrong population; "change format, not path" contradicts it. | Accepted (with A3.3). | Section 4 H5; section 6 |
| A5.5 | Summary 2 | major | As A1.2. | Accepted. | Summary 2 |
| A5.6 | Summary 9 | major | As A4.1; "cannot be told apart" rests on one small study. | Accepted. | Summary 9; P9 headline |
| A5.7 | Sec. 1.3 | minor | Step 3 is stated two ways; knowledge plus trait against knowledge is the right comparison; knowledge is never tested. | Accepted. Step 3 rewritten; a sentence says knowledge is exempt and weak at step 4. | 1.3 |
| A5.8 | Sec. 1.3, P1 | minor | An ordinal interaction still costs the stronger time; "costs the stronger little" has no evidence. | Accepted. | 1.3 step 2; P1 means |
| A5.9 | Sec. 3, P11 | minor | Text cohesion studies are the nearest tested analogue of warrant density, and mixed. | Accepted; added as abstracts. | P11 third bullet; section 3 point 5; follow-up 2 |
| A5.10 | Sec. 3 | minor | Field O's locus-of-control and Cook leads are not mentioned. | Accepted. | P1 other traits; section 3 point 4 |
| A5.11 | Summary | minor | Four summary confidences drop the split given in the findings. | Accepted; splits copied. | Summary 3, 6, 8, 11 |
| A5.12 | Sec. 4 | minor | Rows do not match the findings' brackets; H15 missing; H16 and H23 overstated; H13 misattributed; proposal P2 ignores explicit probes; H19 ignores the Orvis crossover. | Accepted. Section 4 rebuilt so each row cites exactly the findings that name it. | Section 4 |
| A5.13 | Q109 | minor | "Tested floor"; the authors' inference that small settings are feasible is omitted; "motivational prompts" dropped. | Accepted. | Q109; P5 |
| A5.14 | Q46, Q41, Q128 | minor | Q46 is answered only for option d; Q41's "not a gate" is inference; Q128 option c overstated. | Accepted. | Section 5 |
| A5.15 | Sec. 6 | minor | Metacognitive calibration, aptitude spread in the audience, and self-directed adults are missing. | Accepted; each routed. | Section 6 |

### 7.3 Check of the corrections

A separate agent, which had written neither the draft nor the corrections, compared every row of 7.2 with the body and checked several corrected figures against the downloaded sources (Fuchs 2014, Edelsbrunner 2025 section 3, Kalyuga 2007, Alcock et al. 2015, Herzog and Goldwater 2025, Little and Nepangue 2025). It found 68 rows done and 2 partly done: summary item 11 still gave one confidence where P11 gives two (A3.13), and two rows of section 4 cited findings whose brackets did not name the hypothesis (A5.12). It also found 14 inconsistencies that the corrections had left or created (among them "the one learner variable" surviving in two places, two framings of the proposal P1 ruling, a summary idea that contradicted the corrected section 1.3, an unsupported citation of P5 for calibration, and an incomplete sample size), and 4 older problems (citations used only in brackets, a duplicated source, a possible second fixed-sequence comparison, and a missed interaction in P10). All 20 were fixed in the body and section 8 before the final commit.

### 7.4 What the attack tried and could not break

- **Numbers and quotes.** Every attacker re-checked figures against the downloaded texts. Confirmed: Edelsbrunner's "perhaps the only" sentence and the "more than 100 learners" warning; the Salden 2008 means and effect sizes and the "near optimal" quote; the Shareghi Najar 2015 figures; every Koedinger 2023 figure; the Lee 2026 quotes; Sense 2016 correlations; the Lindsey quotes, 179 pupils, 16.5%, 10.0% and d = 0.88; the Kizilcec figures; the Pinto and Tall, Mejía-Ramos and Alcock 2001 quotes; Hodds 2014 effect sizes and interaction test; Inglis and Alcock 2012 figures; Deslauriers 2019 coefficients; the Vallerand 2003 cyclist figures; the Curran 2015 correlations; the Poropat d values; the Orvis crossover as described in its abstract.
- **The four-step test.** No candidate was excluded by step 3 alone; the exclusions rest on step 2 or step 4, so the test did not rig the outcome against traits (A5), though its wording was corrected.
- **Coverage.** None of the nine field-P questions blocks the design; the twelve question verdicts other than Q41, Q46, Q55, Q109 and Q128 were judged right. Field O's leads (Siler and Willows; Hyperproof) were answered honestly; Siler and Willows could not be obtained by the attacker either.
- **Unbroken verdicts.** H12, H14 and H20 held. The labels of H17, proposal P1 ("open, a ruling") and proposal P7 ("touches") held, but their wording or citations were corrected (A2.1, A2.11, A5.12).

## 8. Sources and how they were read

Labels: **full** = read in full (downloaded, text extracted, all read); **part** = read in part (downloaded, named sections read); **abstract**; **snippet** = search snippet only; **account** = known only from another source's account; **not opened**. FETCH marks a source that matters and could not be read, for the owner to obtain.

### 8.1 Aptitude–treatment interactions and tailoring

| Source | How read | Kind; population |
|---|---|---|
| Driscoll, M. P. (1987). Aptitude-treatment interaction research revisited. AECT convention paper. ERIC ED285532. https://files.eric.ed.gov/fulltext/ED285532.pdf | full (OCR text) | T; none |
| Edelsbrunner, P. A., Tetzlaff, L., et al. (2025). Beyond linear regression: statistically modeling aptitude-treatment interactions. Learning and Individual Differences 124, 102812. https://epub.ub.uni-muenchen.de/130307/1/1-s2.0-S1041608025001888-main.pdf | part (abstract, introduction, 2.1–2.3, section 3, conclusion) | T (methods); pupils in a demonstration set |
| Sana, F., & Fenesi, B. (2025). Working memory and instructional fit: reintroducing aptitude–treatment interaction. Behavioral Sciences 15(6), 765. | part | T (narrative review) |
| Bryan, C. J., Tipton, E., & Yeager, D. S. (2021). Behavioural science is unlikely to change the world without a heterogeneity revolution. Nature Human Behaviour 5, 980–989. | abstract | T |
| Snow, R. E. (1991). Aptitude-treatment interaction as a framework for research on individual differences in psychotherapy. J Consult Clin Psychol 59(2). | abstract | T |
| Cronbach, L. J., & Snow, R. E. (1977, 1981). Aptitudes and Instructional Methods. | account (Edelsbrunner 2025; Monaghan 1999) | C-review |
| Tobias, S. (1976). Achievement treatment interactions. | account (Driscoll 1987) | T |
| ERIC EJ204370 (1979). A review of aptitude-treatment interaction studies with the handicapped. Psychology in the Schools. | abstract | C-review; pupils with disabilities |
| Fuchs, L. S., et al. (2014). Does working memory moderate the effects of fraction intervention? J Educ Psychol 106(2), 499–514. https://files.eric.ed.gov/fulltext/ED552820.pdf | part | C (RCT, moderator measured); pupils (243 at-risk fourth graders, 12 weeks) |
| Fuchs, L. S., et al. (2016). Supported self-explaining during fraction intervention. J Educ Psychol 108(4). | abstract | C; pupils (212) |
| Stenning, K., Cox, R., & Oberlander, J. (1995). Contrasting the cognitive effects of graphical and sentential logic teaching. Language and Cognitive Processes 10(3–4), 333–354. https://www.pure.ed.ac.uk/ws/files/26823577/lacp.pdf | part (abstract, sections 4–6) | C (quasi-experiment); undergraduates (not maths: logic, 35 completers) |
| Oberlander, J., Cox, R., & Stenning, K. (1996). Proof styles in multimodal reasoning. CSLI. https://www.pure.ed.ac.uk/ws/files/26556824/sta94.pdf | part | O; same students |
| Monaghan, P., Stenning, K., Oberlander, J., & Sönströd, C. (1999). Integrating psychometric and computational approaches to individual differences in multimodal reasoning. Proc. CogSci 21. https://www.pure.ed.ac.uk/ws/files/26501053/10.1.1.32.2687.pdf | part | O; undergraduates (not maths: philosophy, 84) |
| Monaghan, P. (2000). Representation and strategy in reasoning: an individual differences approach. PhD thesis, Edinburgh. hdl:1842/15418 | part (abstract, chapter 6) | C; undergraduates (not maths: linguistics, 17) |
| Kowollik, V. (2009). The interaction between general cognitive ability and training structure: using meta-analysis to investigate ATIs in the training literature. PhD dissertation, Oklahoma. https://shareok.org/bitstreams/ccdee673-d5e6-4b96-bf40-6305db61d4c3/download | part (abstract, introduction) | C-review; other: adult trainees |
| Schwaighofer, M., Bühner, M., & Fischer, F. (2016). Executive functions as moderators of the worked example effect. J Educ Psychol 108(7), 982–1000. | abstract | C; undergraduates (not maths, 76) |
| Höffler, T. N. (2010). Spatial ability: its influence on learning with visualizations. Educ Psychol Rev 22, 245–269. | abstract, plus account in Kühl et al. 2022; FETCH | C-review; not stated |
| Kühl, T., et al. (2022). Review of spatial ability as compensator or enhancer, including an account of Höffler 2010 (p. 1066); found in the gap-fill. | part | C-review |
| Sanchez, C. A., & Wiley, J. (2006). Working memory and seductive images. | account (Sana and Fenesi 2025) | C |
| Kalyuga, S., & Sweller, J. (2004). Measuring knowledge to optimize cognitive load factors during instruction. J Educ Psychol 96(3), 558–568. | abstract | C; pupils (grades 9–10) |
| Kalyuga, S., & Sweller, J. (2005). Rapid dynamic assessment of expertise to improve the efficiency of adaptive e-learning. ETR&D 53, 83–93. | abstract, plus accounts in Kalyuga 2007 and Shareghi Najar et al. 2015, which disagree; FETCH | C (yoked control); pupils (high school, per Kalyuga 2007) |
| Salden, R. J. C. M., Aleven, V., Schwonke, R., & Renkl, A. (2010). The expertise reversal effect and worked examples in tutored problem solving. Instructional Science 38(3), 289–307. | abstract; FETCH | C; pupils (geometry) |
| Shareghi Najar, A., & Mitrovic, A. (2014). Examples and tutored problems: is alternating examples and problems the best instructional strategy? RPTEL 9(3), 439–459. | part | C; undergraduates (not maths: databases, 34) |
| ERIC EJ1248039 (2020). Learning from worked examples, erroneous examples, and problem solving: toward adaptive selection of learning activities. IEEE TLT. | abstract | C; not stated |
| Salden, R. J. C. M., Aleven, V., Renkl, A., & Schwonke, R. (2008). Worked examples and tutored problem solving: redundant or synergistic forms of support? Proc. CogSci 30, 589–594 (conference version of the 2009 Topics in Cognitive Science article). https://ndownloader.figshare.com/files/11899247 | full | C; pupils (57 German grades 9–10; 51 US ninth graders) |
| Kalyuga, S. (2007). Expertise reversal effect and its implications for learner-tailored instruction. Educ Psychol Rev 19, 509–539. https://www.uky.edu/~gmswan3/EDC608/Kalyuga2007_Article_ExpertiseReversalEffectAndItsI.pdf | part (pp. 531–532) | T (review); pupils |
| Shareghi Najar, A., Mitrovic, A., & McLaren, B. M. (2015). Examples and tutored problems: adaptive support using assistance scores. IJCAI 2015, 4317–4323. https://www.ijcai.org/Proceedings/15/Papers/614.pdf | full | C; undergraduates (not maths: databases, 46) |
| Shareghi Najar, A., Mitrovic, A., & McLaren, B. M. (2016). Learning with intelligent tutors and worked examples: selecting learning activities adaptively leads to better learning outcomes than a fixed curriculum. UMUAI 26(5), 459–491. | abstract, read via a summarising fetch tool; FETCH | C |
| Fraulini, N. W., et al. (2024). Adaptive training instructional interventions: a meta-analysis. Military Psychology. | abstract | C-review; other: military trainees |
| Pashler, H., et al. (2008); Clinton-Lisell, V., & Litzinger, C. (2024); Rogowsky, B. A., et al. (2015, 2020); Tetzlaff, L., et al. (2025); Cook, D. A., et al. (2009) | account (field O report, O6; field A report, A7) | C, C-review |

### 8.2 Learning rate, forgetting and pooled data

| Source | How read | Kind; population |
|---|---|---|
| Koedinger, K. R., Carvalho, P. F., Liu, R., & McLaughlin, E. A. (2023). An astonishing regularity in student learning rate. PNAS 120(13), e2221311120. Europe PMC full text PMC10068755 | part (whole main text; supplement not read) | O (modelling of logs); pupils and undergraduates (mixed subjects), 6,946 |
| Lee, et al. (2026). Revisiting the regularity of student learning rate: sensitivity to which observations are included. L@S '26. https://arxiv.org/pdf/2605.01690 | full | O (reanalysis) |
| Simpson, Norberg, & Fancsali (2024). Replicating an "astonishing regularity in student learning rate". EDM 2024. Zenodo 12729850 | part | O; pupils (about 15,000) |
| Beauchesne, et al. (2026). Personalized AI practice replicates learning rate regularity at scale. arXiv:2604.03246 | part | O; other: users of a test-preparation app (7,161); company authors |
| Lee, J. I., & Brunskill, E. (2012). The impact on individualizing student models on necessary practice opportunities. EDM 2012. | full | O; pupils (265) |
| Yudelson, M., Koedinger, K. R., & Gordon, G. J. (2013). Individualized Bayesian knowledge tracing models. AIED 2013. | full | O; pupils (algebra logs) |
| Pardos, Z., & Heffernan, N. (2010). Modeling individualization in a Bayesian networks implementation of knowledge tracing. UMAP. | account (Yudelson 2013); FETCH | O; pupils |
| Eagle, M., et al. (2016). Predicting individual differences for learner modeling in intelligent tutors from previous learner activities. UMAP. | abstract; FETCH | O |
| Doroudi, S., & Brunskill, E. (2019). Fairer but not fair enough: on the equitability of knowledge tracing. LAK. | abstract | simulation |
| Zerr, C. L., et al. (2018). Learning efficiency: identifying individual differences in learning rate and retention in healthy adults. Psychological Science 29(9), 1436–1450. | abstract (NCBI); body figures read via a summarising fetch tool, unchecked; FETCH | O; other: adult crowd workers (281) and adults from one city (92; 46 at three years) |
| Sense, F., Behrens, F., Meijer, R. R., & van Rijn, H. (2016). An individual's rate of forgetting is stable over time but differs across materials. Top Cogn Sci 8(1), 305–321. https://pure.rug.nl/ws/files/65793556/Sense_et_al_2016_Topics_in_Cognitive_Science.pdf | full | O; undergraduates (not maths: psychology, 67) |
| Sense, F., Meijer, R. R., & van Rijn, H. (2018). Exploration of the rate of forgetting as a domain-specific individual differences measure. Front Educ 3, 112. | part | O; undergraduates (not maths, 66) |
| van der Velde, M., Sense, F., Borst, J., & van Rijn, H. (2021). Alleviating the cold start problem in adaptive learning using data-driven difficulty estimates. Comput Brain Behav 4, 231–249. | part | C (preregistered); undergraduates (not maths), other: adult crowd workers |
| van der Velde, M., et al. (2024). Large-scale evaluation of cold-start mitigation in adaptive fact learning. UMUAI. OSF preprint z3vtn | part | O (simulation on logs); pupils (about 140,000) |
| Lindsey, R. V., Shroyer, J. D., Pashler, H., & Mozer, M. C. (2014). Improving students' long-term knowledge retention through personalized review. Psychological Science 25(3), 639–647. Online-first copy at https://scottbarrykaufman.com/wp-content/uploads/2014/01/Lindsey-et-al.-2014.pdf | full (main text and appendix; supplement not obtained, FETCH). Two printed t values in this copy (t(169) = 1.01, t(175) = 1.11) cannot match the stated p and d and are not quoted | C (within-pupil randomisation); pupils (179, grade 8) |
| Settles, B., & Meeder, B. (2016). A trainable spaced repetition model for language learning. ACL. | part | C (engagement A/B tests), O; other: Duolingo users |
| Tabibian, B., et al. (2019). Enhancing human learning via spaced repetition optimization. PNAS 116(10). | part | O (natural experiment); other: Duolingo users |
| Steenbergen-Hu, S., Makel, M. C., & Olszewski-Kubilius, P. (2016). What one hundred years of research says about the effects of ability grouping and acceleration. Rev Educ Res 86(4), 849–899. | part (from a third-party mirror; FETCH the journal copy) | C-review (second order); pupils |
| Park, G., Lubinski, D., & Benbow, C. P. (2013). When less is more: effects of grade skipping on adult STEM productivity. J Educ Psychol 105(1). | part | O (40-year longitudinal); other: mathematically precocious adolescents |
| Arlin, M. (1984). Time variability in mastery learning. AERJ 21(1). | abstract | O; pupils |
| Kulik, C.-L. C., Kulik, J. A., & Bangert-Drowns, R. L. (1990). Effectiveness of mastery learning programs. Rev Educ Res 60(2). | abstract | C-review |
| Kizilcec, R. F., et al. (2020). Scaling up behavioral science interventions in online education. PNAS 117(26). Europe PMC PMC7334459 | part | C (field experiments); other: adult online learners (269,169) |

### 8.3 Habits of provers and mathematicians

| Source | How read | Kind; population |
|---|---|---|
| Alcock, L., & Weber, K. (2010). Referential and syntactic approaches to proving. RCME VII, CBMS Issues 16, 101–123. https://ndownloader.figshare.com/files/16982648 | part | O; undergraduates (maths, 11) |
| Pinto, M., & Tall, D. (1999). Student constructions of formal theory: giving and extracting meaning. PME 23, 4, 65–72. ERIC ED436403 | full | O; undergraduates (maths) |
| Pinto, M., & Tall, D. (2002). Building formal mathematics on visual imagery. FLM 22(1), 2–10. | part (OCR) | O, T; undergraduates (maths, one case) |
| Weber, K. (2004). A framework for describing the processes that undergraduates use to construct proofs. PME 28, 4, 425–432. | part (page images) | O; undergraduates (maths, 14) |
| Weber, K., & Alcock, L. (2004). Semantic and syntactic proof productions. ESM 56, 209–234. | abstract | O; undergraduates (maths) |
| Mejía-Ramos, J. P., Weber, K., & Fuller, E. (2015). Factors influencing students' propensity for semantic and syntactic reasoning in proof writing. IJRUME 1, 187–208. | part | O; undergraduates (maths, one case of 12) |
| Alcock, L., & Simpson, A. (2004, 2005). Convergence of sequences and series (parts 1 and 2). ESM 57, 1–32; 58, 77–100. | abstract (ERIC), plus the accounts below; FETCH | O; undergraduates (maths, 18) |
| Alcock, L. J. (2001). Categories, definitions and mathematics: student reasoning about objects in analysis. PhD thesis, Warwick. https://ndownloader.figshare.com/files/68461090 | part (pp. 61–62, 70–71, 171, 180–181, 196, 228–231, 278–281, 326); that it is the study behind the 2004 and 2005 papers is this report's inference from matching design | O; undergraduates (maths, 18) |
| Alcock, L., & Simpson, A. (2009). Ideas from mathematics education: an introduction for mathematicians. MSOR booklet. https://ndownloader.figshare.com/files/16981961 | part (ch. 3) | T |
| Martin, J. H. (2009). Expert conceptualizations of the convergence of Taylor series. Doctoral dissertation (pp. 33–34 summarise Alcock and Simpson 2004, 2005). | part | T |
| Alcock, L., & Inglis, M. (2008). Doctoral students' use of examples in evaluating and proving conjectures. ESM 69, 111–129. | part | O; graduate students (maths, 2) |
| Alcock, L. (2009). Teaching proof to undergraduates: semantic and syntactic approaches. ICMI Study 19. | full | T; mathematicians (2) |
| Burton, L. (1999). The practices of mathematicians. ESM 37, 121–143; (1999) Why is intuition so important. FLM 19(3); (2004) Mathematicians as Enquirers. | abstract; part; snippet and accounts | T; mathematicians (70) |
| Duffin, J., & Simpson, A. (2006); Weber, K. (2009); Moutsios-Rentzos, A. (2009) | account (Mejía-Ramos 2015) | O; graduate students, undergraduates (maths) |
| Moutsios-Rentzos, A., & Simpson, A. (2010). The thinking styles of university mathematics students. Acta Didactica Napocensia 3(4). | part | O; undergraduates and graduate students (maths, 238) |
| Presmeg, N. C. (1986). Visualisation in high school mathematics. FLM 6(3), 42–46. | full | O; pupils (54 visualisers), teachers (13) |
| Presmeg, N. C. (1986). Visualisation and mathematical giftedness. ESM 17. | snippet | O; pupils |
| Borromeo Ferri, R. (2012). Mathematical thinking styles and their influence on teaching and learning mathematics. ICME-12. | part | O, T; pupils |
| Krutetskii (1976); Hadamard (1945) | account | T |
| Chabris, C. F., et al. (2017). Spatial and object visualization cognitive styles: validation studies in 3839 individuals. PsyArXiv 98hw3. | part | O; other: adult online participants (retest 130) |
| Höffler, T. N., Koć-Januchta, M., & Leutner, D. (2017). More evidence for three types of cognitive style. Applied Cognitive Psychology 31(1). | part | O; undergraduates (32, mixed majors) |
| Koć-Januchta, M. M., Höffler, T. N., Eckhardt, M., & Leutner, D. (2019). Does modality play a role? Visual-verbal cognitive style and multimedia learning. J Comput Assist Learn 35, 747–757. | abstract; the same study as chapter 5 of Koć-Januchta's 2016 thesis (https://duepublico2.uni-due.de/servlets/MCRFileNodeServlet/duepublico_derivate_00042738/Koc-Januchta_Diss.pdf), read in full; published version FETCH | C; undergraduates (not maths: mainly biology, 197) |
| Höffler, T. N., Prechtl, H., & Nerdel, C. (2010). The influence of visual cognitive style when learning from instructional animations and static pictures. Learning and Individual Differences 20, 479–483. | abstract, plus account in Koć-Januchta 2016; FETCH | C |
| Zeman, A., et al. (2020). Phantasia: the psychological significance of lifelong visual imagery vividness extremes. Cortex 130, 426–440. OSF preprint sfn9w | part (preprint) | O; other: self-selected adults (2,400) |
| Crowder, A. (2018). Differences in spatial visualization ability and vividness of spatial imagery between people with and without aphantasia. PhD, VCU. | abstract | O; other: adults |
| Cavazos, J. T., et al. (2025). Living and learning with a blind mind's eye. Frontiers in Psychology 16. Europe PMC PMC12612682 | part | O; undergraduates (not maths, 450) |
| Baron-Cohen, S., et al. (2007). Mathematical talent is linked to autism. Human Nature 18, 125–131. | abstract | O; undergraduates (maths 378, others 414) |
| Inglis, M., & Alcock, L. (2012). Expert and novice approaches to reading mathematical proofs. JRME 43(4), 358–390. https://mjinglis.github.io/files/JRME_EyeMovements.pdf | part | O; undergraduates (maths, 18), mathematicians (12) |
| Hodds, M., Alcock, L., & Inglis, M. (2014). Self-explanation training improves proof comprehension. JRME 45(1), 62–101. https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf | part | C; undergraduates (maths, 76; 32; 107) |
| Alcock, L., Hodds, M., Roy, S., & Inglis, M. (2015). Investigating and improving undergraduate proof comprehension. Notices AMS 62(7). | part | C-review (own studies); undergraduates (maths) |
| Weber, K. (2015). Effective proof reading strategies. IJRUME 1, 289–314. | part | O, T; undergraduates (maths, 4), mathematicians (83) |
| Iannone, P., Inglis, M., Mejía-Ramos, J. P., Simpson, A., & Weber, K. (2011). Does generating examples aid proof production? ESM 77, 1–14. | part | C; undergraduates (maths, 53) |
| Attridge, N., & Inglis, M. (2013). Advanced mathematical study and the development of conditional reasoning skills. PLOS ONE 8, e69399. | part | O; pupils (124, aged 15+) |
| Stylianou, D. A. (2002). On the interaction of visualization and analysis. JMB 21. | not opened; FETCH | O; mathematicians |

### 8.4 Preference, rule and exemplar learners

| Source | How read | Kind; population |
|---|---|---|
| Deslauriers, L., et al. (2019). Measuring actual learning versus feeling of learning. PNAS 116(39). Europe PMC PMC6765278 | part | C (crossover design); undergraduates (not maths: physics, 149) |
| Clark, R. E. (1980). Do students enjoy the instructional method from which they learn the least? ERIC ED188601; and Clark (1982). Antagonism between achievement and enjoyment in ATI studies. Educational Psychologist 17(2), 92–101 | abstracts only; FETCH both | C-review (of ATI studies) |
| Lehmann, J., & Seufert, T. (2020). The interaction between text modality and the learner's modality preference. Frontiers in Psychology 10, 2820. | part | C; other: university students, mostly psychology (42) |
| Kirschner, P. A., & van Merriënboer, J. J. G. (2013). Do learners really know best? Educational Psychologist 48. | not obtained; FETCH | T |
| Herzog, & Goldwater (2025). Evidence for rule versus exemplar learning strategies as stable individual differences independent from working memory. Memory & Cognition 54. Europe PMC PMC12864303 | part | O (correlational); other: adult crowd workers (96) |
| McDaniel, M. A., Cahill, M. J., Robbins, M., & Wiener, C. (2014). Individual differences in learning and transfer: stable tendencies for learning exemplars versus abstracting rules. JEP: General 143(2). | abstract | C/O (laboratory) |
| Little, J. L., & Nepangue (2025). Whether interleaving or blocking is more effective for long-term learning depends on one's learning strategy. Behavioral Sciences 15(5), 662. | part | C; other: adults (psychology students and crowd workers; 201 in experiment 1, about 290 analysed in experiment 2) |
| Siler, S. A., & Willows, K. J. (2014). Individual differences in the effect of relevant concreteness on learning and transfer of a mathematical concept. Learning and Instruction 33, 170–181. | not obtained, no abstract anywhere; known only from four citing works' one-line accounts; FETCH | C (per citing accounts); population unknown |
| Renninger, K. A., Gantt, A. L., & Lipman, P. (2022). Comprehension of argumentation in mathematical text: what is the role of interest? ZDM 55. | abstract | O; undergraduates (64) |
| Kornell, N., Castel, A. D., Eich, T. S., & Bjork, R. A. (2010). Spacing as the friend of both memory and induction in young and older adults. Psychology and Aging 25(2). | part | C; undergraduates (not maths, 64), other: older adults (48) |

### 8.5 Passion, personality, adults

| Source | How read | Kind; population |
|---|---|---|
| Vallerand, R. J., et al. (2003). Les passions de l'âme: on obsessive and harmonious passion. JPSP 85(4), 756–767. | full | O; undergraduates (539), other: football players, cyclists (59), gamblers |
| Curran, T., Hill, A. P., Appleton, P. R., Vallerand, R. J., & Standage, M. (2015). The psychology of passion: a meta-analytical review. Motivation and Emotion 39, 631–655. https://ray.yorksj.ac.uk/id/eprint/856/1/ | part | C-review of correlational studies (94); mixed |
| Vallerand, R. J. (2012). The role of passion in sustainable psychological well-being. Psychology of Well-Being 2, 1. | part | T |
| Stoeber, J., et al. (2011). Passion and motivation for studying. Educational Psychology 31(4). | part | O; undergraduates (not maths, 103) |
| Cheyroux, P., et al. (2025). Nurses' trajectories of harmonious and obsessive passion. Applied Psychology 74. | part | O; other: nurses (622) |
| El-Gazar, H. E., et al. (2023). Job crafting intervention and harmonious work passion. J Nursing Management. | abstract | C; other: nurses (94) |
| Whelan, E., & Clohessy, T. (2020). Social dimension of fitness apps and passion. Information Technology & People 34(1). | abstract; FETCH | O; other: fitness-app users (272) |
| Przybylski, A. K., et al. (2009). Having to versus wanting to play. CyberPsychology & Behavior 12(5). | abstract | O; other: video-game players |
| Rousseau 2002; Mageau 2009; Bélanger and colleagues 2013 (the induction studies; the failure-information paper is in 8.6); Gillet 2023; Fernet 2014 | account (Vallerand 2012; Curran 2015; Cheyroux 2025) | various |
| Vallerand, R. J., et al. (2007, 2008) on passion and deliberate practice | not opened; FETCH | O |
| Poropat, A. E. (2009). A meta-analysis of the five-factor model of personality and academic performance. Psychological Bulletin 135(2). | part | C-review of correlational studies; pupils and students |
| Liu, Q., & Nesbit, J. C. (2024). Need for cognition and academic achievement: a meta-analysis. Rev Educ Res 94(2). | abstract | C-review of correlational studies |
| von Stumm, S., Hell, B., & Chamorro-Premuzic, T. (2011). The hungry mind. Perspectives on Psychological Science 6(6). | abstract; FETCH | C-review |
| Ackerman, P. L. (1996). Adult intelligence. PARE 5(8). | full | T |
| Ackerman, P. L. (1996). A theory of adult intellectual development. Intelligence 22(2). | not opened; FETCH | T |
| Ackerman, P. L., & Beier, M. E. (2006); Beier, M. E., & Ackerman, P. L. (2005) | abstract; FETCH | O; other: adults aged 18–69 (141; 199) |
| Orvis, K. A., et al. (2011). E-nabled for e-learning? Human Performance 24(1), 60–78. | abstract; FETCH | C; not stated |
| Gully, S. M., et al. (2002). The impact of error training and individual differences on training outcomes. J Appl Psychol 87(1). | abstract; FETCH | C (181) |
| Kalinoski, Z. T. (2009). Error management training: further tests of mediation and moderation. MS thesis, Wright State. | part | C, T; undergraduates (not maths, 181 analysed of 218) |
| Kanfer, R., & Ackerman, P. L. (1989). Motivation and cognitive abilities. J Appl Psychol 74(4). | abstract | C; other: Air Force trainees |
| Kizilcec, R. F., & Schneider, E. (2015). Motivation as a lens to understand online learners. ACM TOCHI 22(2). | part | O; other: adult online learners (71,475) |
| Maddox, G. B., & Balota, D. A. (2015). Retrieval practice and spacing effects in young and older adults. Memory & Cognition 43(5). | part | C; undergraduates, other: older adults |
| Park, D. C., et al. (2014). The Synapse Project. Psychological Science 25(1). | abstract | C; other: older adults |
| Caviola, S., et al. (2017). Stress, time pressure, strategy selection and math anxiety. Frontiers in Psychology 8. | part | T (review) |
| Park, D., Ramirez, G., & Beilock, S. L. (2014). The role of expressive writing in math anxiety. JEP: Applied 20(2). | abstract | C; students (80) |

### 8.6 Sources first found by attacking agents

Each was read by the attacking agent named in section 7, at the level shown; this report's writer did not re-read them, except where section 7 says a passage was confirmed.

| Source | How read | Kind; population |
|---|---|---|
| Monaghan, P., & Stenning, K. (1998), title not seen: a replication of the Hyperproof interaction in syllogistic reasoning, as cited in Monaghan et al. 1999. | account (Monaghan et al. 1999) | C; undergraduates (not maths) |
| Fuchs, L. S., Geary, D. C., et al. (2013), title not seen: an earlier trial with a fluency-compensation result, as cited in Fuchs et al. 2014. | account (Fuchs et al. 2014) | C; pupils |
| Swanson, H. L., et al. (2015). Strategy instruction and working memory in children with mathematics difficulties. Frontiers in Psychology. doi:10.3389/fpsyg.2015.01099 | abstract | C; pupils (204 third graders) |
| Scaffolding of learning activities: aptitude-treatment-interaction effects in math? (2025). Learning and Instruction. doi:10.1016/j.learninstruc.2025.102177 | abstract | C; pupils (332 sixth graders) |
| Riding, R., & Douglas, G. (1993); Plass, J. L., et al. (1998) | account (Höffler et al. 2017) | C; students |
| Dansereau, D. F., et al. (1979); Sharps (1974); Whitener, E. M. (1989) | account (Kowollik 2009) | C, C-review |
| Graesser, A. C. (2014). AutoTutor and family. IJAIED. doi:10.1007/s40593-014-0029-5; D'Mello et al. (2010) | abstract; D'Mello FETCH | T (review); undergraduates |
| Connor, C. M., et al. (2011). Testing the impact of child characteristics × instruction interactions on third graders' reading comprehension. Reading Research Quarterly 46(3). doi:10.1598/rrq.46.3.1 | abstract; FETCH | C (cluster-randomised); pupils (448) |
| Kalyuga, S. (2006); Salden, R. J. C. M., et al. (2004, 2006); Camp, G., et al. (2001) | account (Kalyuga 2007) | C; pupils, other: air-traffic-control trainees |
| Eglington, L. G., & Pavlik, P. I. (2022). How to optimize student learning using student models that adapt rapidly to individual differences. IJAIED. doi:10.1007/s40593-022-00296-0 | abstract | O (simulation and logs; six datasets) |
| Goldwater, M. B., Don, H. J., Krusche, M. J. F., & Livesey, E. J. (2018). Relational discovery in category learning. JEP: General. doi:10.1037/xge0000387 | abstract | C; other: adults (laboratory) |
| Little, J. L., Nepangue, & Longares (2025). Learning and Individual Differences (Experiments 1a and 1b: self-reported strategy × sequence). | abstract, plus account in Little and Nepangue 2025 section 4.2 (confirmed by this report) | C; other: adults |
| Kollar, I., et al. (2014). Effects of collaboration scripts and heuristic worked examples on the acquisition of mathematical argumentation skills of teacher students with different levels of prior achievement. Learning and Instruction. doi:10.1016/j.learninstruc.2014.01.003 | abstract | C; other: beginning mathematics teacher students (101) |
| Schwaighofer, M., Vogel, F., Kollar, I., et al. (2017). How to combine collaboration scripts and heuristic worked examples to foster mathematical argumentation: when working memory matters. ijCSCL. doi:10.1007/s11412-017-9260-z | title only; FETCH | C |
| McNamara, D. S., Kintsch, E., Songer, N. B., & Kintsch, W. (1996). Are good texts always better? Cognition and Instruction 14(1); O'Reilly, T., & McNamara, D. S. (2007). Discourse Processes. doi:10.1080/01638530709336895; a 2025 study of cohesion in program code (title not seen) | abstract | C; pupils, undergraduates (not maths, 143), other: programmers |
| Bélanger, J. J., Lafrenière, M.-A. K., Vallerand, R. J., & Kruglanski, A. W. (2013). Driven by fear: the effect of success and failure information on passionate individuals' performance. JPSP 104(1), 180–195. doi:10.1037/a0029585 | abstract, plus account in Curran 2015 | C; undergraduates and other adults |
| Dowaliby, F. J., & Schumer, H. (1973). Teacher-centered versus student-centered mode of college classroom instruction as related to manifest anxiety. J Educ Psychol. doi:10.1037/h0034590; a 1980 study of achievement anxiety × instructional mode | title and abstract | C; undergraduates |
| Inglis, M., & Simpson, A. (2008, 2009) on conditional reasoning in mathematics undergraduates | account (Attridge and Inglis 2013) | O; undergraduates (maths) |


### 8.7 Searches and failures

Web searches: 18 in the sweep (4, 3, 7 and 4 by strand), 12 in the gap-fill (6 and 6), and 29 searches or search-interface queries by the five attackers (5, 2, 8, 8 and 6; two attackers counted OpenAlex queries against a cap of five meant for web searches and exceeded it by three each). None was refused. Most finding was done through the OpenAlex, ERIC, Europe PMC, Crossref, Semantic Scholar, OSF and Zenodo interfaces. Publisher pages (PMC article pages, Wiley, Springer, ScienceDirect, ACM, SAGE, the Durham repository) often refused downloads with bot checks. One check of an archived copy was refused by the session's permission rules and not repeated; one later attempt on an archived copy failed in transit. Two sources were seen only through a summarising fetch tool (Zerr et al. 2018's body figures; Shareghi Najar et al. 2016's abstract) and are labelled so.

## 9. How this report was made

One unattended session wrote this report from 23:26 UTC on 30 November to about 01:15 UTC on 1 December 2026. It read the brief, the vision statement, the index, the case study (summary, section 5.1 and the nine questions routed to field P), the scouting summary, and the parts of the field O, A and I reports that touch this field, then ran four phases.

1. **Sweep** (workflow wf_096bd1dd-14d): four agents at once, one per strand: presentation and order; pace, schedule and estimates; habits of provers and mathematicians; non-cognitive traits and adults. Each was given the four-step test of section 1.3 and the case-study questions of its strand, read field O's and field A's reports only to avoid repeating them, and wrote notes with verbatim quotes and an exact label for how each source was read.
2. **Gap-fill** (workflow wf_3b6ef05d-73b): two reading agents tried to obtain the sources that carried findings but had been read only as abstracts. They obtained the conference version of Salden et al., the full Shareghi Najar et al. 2015, the full main text of Lindsey et al. 2014, a thesis chapter for Koć-Januchta et al. and the thesis behind Alcock and Simpson; they could not obtain Siler and Willows 2014, Orvis et al. 2011, Gully et al. 2002, Clark 1982 or the Lindsey supplement. Two results came out weaker in full text than in their abstracts (Salden; Kalyuga and Sweller), and the draft was corrected.
3. **Attack** (workflow wf_34a54f82-b46): five agents at once, each assigned findings by number, with the downloaded texts. 70 objections, 21 major; all answered in section 7.
4. **Check of corrections**: one agent compared section 7.2 with the body (section 7.3).

The session wrote and revised the report itself between phases, and consulted an advisor tool (a separate reviewer model) before starting work and before finishing.

**What was refused or failed.** No web search was refused. Many downloads were refused by publishers' bot checks (PMC article pages, Wiley, Springer, ScienceDirect, ACM, SAGE, the Durham repository); one check of an archived copy was refused by the session's permission rules and not repeated. No agent failed. Two attackers ran more search-interface queries than their cap (section 8.7).

**Cost record.**
- Agent runs: 12 (sweep 4, gap-fill 2, attack 5, check 1); at most five at once (the attack). The five attackers together made 29 search or search-interface queries, so the brief's guide of at most four search-heavy agents at once was exceeded by one during the attack.
- Subagent tokens: about 3.1 million (sweep 1.37 million, gap-fill 0.46 million, attack 1.08 million, check 0.22 million).
- Elapsed: about 1 hour 50 minutes (23:26 to about 01:15 UTC), with no stalls.
- Models: the main session ran on the model the brief names; the session record, checked at the start and again before the final commit, showed that model served the latest turn and no fallback. Workflow agents and the subagent inherited the session's model (no override was set; not verified per agent). The advisor tool is backed by a separate reviewer model, the one named in the branch's settings. This session's rules keep model identifiers out of repository files, so they are not printed here.
- Workflow tool: worked for all three workflows, with no stall for approval; the first attack launch was rejected for a quoting error in the script and relaunched at once. The check ran as an ordinary subagent.
- `tools/validate.py` and `pytest` passed before every commit.
