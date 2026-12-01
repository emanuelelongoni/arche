<!-- STATE
Milestone: draft with gap-fill folded in (1 December 2026, 00:24 UTC). Started 30 November 2026, 23:26 UTC.
Done: plan; sweep (wf_096bd1dd-14d, four agents); gap-fill (wf_3b6ef05d-73b, two agents); every section drafted except 7 (objections) and the final cost record.
Running: attack workflow wf_34a54f82-b46 (five attackers: A1 P1-P2, A2 P3-P5, A3 P6, P7, P11, A4 P8-P10, A5 summary and sections 1, 3-6), launched 00:27 UTC.
Next: answer every objection in section 7 and correct the body; a check that corrections appear; final commit "Field P report: complete".
Sweep and gap-fill notes live in the session scratchpad (not durable). A fresh session should treat section 8 as the record of what was read.
-->

# Field P report

*Individual differences (ticket #28).*

## Summary for the owner

**What was done.** Agents searched and read the research on whether learners differ in ways that should change what is best for each: traits crossed with teaching methods, per-learner speed and forgetting in adaptive systems, the habits of provers, and passion and personality. Every candidate was held to one test (section 1.3): it must be measurable in one person, change which teaching works, beat routing on what the learner already knows, and come from people like Archē's. About 130 sources were listed and about 75 read in full or in part. None studied adults who study proof-based mathematics for years for its own sake.

**Findings, and what each means for Archē.**

1. **No trait other than present knowledge has a replicated reversal of which teaching works** (P1). A 2025 methods paper calls prior knowledge "perhaps the only" interaction that generalises. *For Archē:* the profile that steers teaching is a knowledge profile (H22). *Confidence:* medium-high that none is established; low that none exists, since most tests were far too small.
2. **Routing on present knowledge beat fixed sequences in tutors** (P2), in small, short studies of procedures. *For Archē:* support thins as the record shows knowledge. *Confidence:* medium on direction, low on size.
3. **Learners differ far more in where they start than in speed per practice opportunity** (P3), but the "equal speed" estimate is fragile. *For Archē:* estimate hours from the unit and the learner's holdings, not a speed trait. *Confidence:* medium.
4. **For forgetting, what the unit is matters more than who the learner is** (P4). *For Archē:* model forgetting per kind of unit, never as one global trait. *Confidence:* medium for word lists; unknown for proofs.
5. **The personalisation with evidence rests on data pooled across learners** (P5). *For Archē:* Q109 binds; pooled priors rank no one, but whether they are "comparison" is the owner's ruling. *Confidence:* medium.
6. **Prover habits are real, not shown stable across areas, and no typology was tested as a teaching rule** (P6). *For Archē:* read a "leaning" per area and period from work; store no type. *Confidence:* medium.
7. **Pushing against a habit was never tested; a generic push towards expert proof reading worked** (P7). *For Archē:* prompt the move a learner does not make. *Confidence:* low to medium.
8. **What learners prefer or believe helps them is a poor guide to what does** (P8). *For Archē:* declared taste may choose what is offered, not the method. *Confidence:* medium.
9. **Harmonious and obsessive passion cannot be told apart from study time and do not change which teaching works** (P9). *For Archē:* no passion score; design for autonomy, without recognition. *Confidence:* medium.
10. **Personality and curiosity predict learning but were not shown to change its best form; age does not reverse spacing** (P10). *Confidence:* medium; low on two adult-training interactions.
11. **"Proof experience" is present knowledge; that stated warrants help weak readers and hinder strong ones is untested** (P11). *Confidence:* low.

**Where O meets P.** The climb from examples may differ between learners, but what sets it is what they know, not a type; habits call for prompts, not separate routes (section 3).

**What stays unknown.** Everything about learners who study for years; whether any trait interaction holds in proof; how few observations a per-learner parameter needs; whether pushing against a habit helps.

**Ideas not considered before.**
- The four-step test as a gate on every field the profile holds.
- Hours as opportunities per unit times what the learner lacks, with a per-learner multiplier starting at one.
- Forgetting parameters per kind of unit; a "leaning" computed within one area and window.
- A non-pictorial route beside every pictorial explanation, for learners without visual imagery.
- A normed trait score is a comparison with other learners by construction (proposal P1).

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

H1 to H27 are the hypotheses of the vision statement. P1 to P9 *as proposals* are its nine proposals not yet ruled on, numbered as in the case study (its section 1.2): P1 no points, streaks or comparison between learners; P2 the profile drawn only from ordinary work after the entrance examination; P3 AI spent at authoring, not at each act; P4 three content states; P5 one unit of one kind, the lesson computed; P6 every connection with a reason; P7 estimated hours kept out of the daily view; P8 alternative proofs in Archē's own Lean; P9 gaps on routes set build order. To avoid a clash, this report's findings are written **P1 to P11 in bold** where they are findings and "proposal P1" where they are proposals. Q numbers are the case study's questions.

**Grading.** After each finding a bracket gives the kind of evidence and who was studied:

- `C` controlled study (conditions compared, usually at random); `C-review` a meta-analysis or review of controlled studies; `O` observation (interviews, case studies, surveys, logs, correlational studies); `T` expert testimony (theory, reviews in prose, mathematicians' accounts); `I` this report's own inference.
- Who was studied: *pupils* (school), *undergraduates* ("maths" or "not maths"), *graduate students*, *mathematicians*, or *other:* named exactly.

Section 8 says how each source was read: read in full, read in part, abstract only, search snippet only, known only from another source's account, or recalled, not opened. A figure in a finding that rests on a source not read in full or in part says so.

### 1.3 The test a profile variable must pass

A trait that predicts how well people learn does not, by that alone, change what is best for any one of them. A variable may change a learner's path only if there is evidence for all four steps:

1. **Measurable in one person.** It can be measured reliably in one learner, from what Archē could observe or ask.
2. **Interacts with a teaching choice.** It changes which teaching works. An *ordinal* interaction means one method helps one group more than another but is never worse for anyone. A *crossover* (disordinal) interaction means the best method flips between groups. Only a crossover forces different paths; an ordinal one can be met by one default that suits the weaker group.
3. **Routing on it beats routing on knowledge.** Assigning methods by the variable beat assigning them by present knowledge alone, or beat no routing.
4. **Population close enough.** The people studied resemble adults who study proof-based mathematics for years.

A missing interaction in a small study is not evidence of none: early aptitude researchers warned that a test of an interaction needs more than 100 learners in each condition (Cronbach and Snow 1981, as quoted by Edelsbrunner et al. 2025). Most studies below are far smaller.

**One warning for every finding.** Almost no study ran beyond a few weeks; almost none used proofs. Most "learners" are school pupils, undergraduates in other subjects, online crowd workers, or adult trainees.

## 2. Findings

### P1. No trait other than present knowledge has a replicated crossover with a teaching choice that a platform could route on

**What was found.**

- *The history of the search.* Aptitude–treatment interaction (ATI) research, the study of whether a learner's traits change which teaching works for them, began in the 1950s. A 1987 review summarised it: "this research has yielded and continues to yield little in the way of clearcut, replicable results"; "a consistent finding of ATI studies was that students' familiarity with the subject matter being taught is important ... regardless of any other intervening personological variables" (Driscoll 1987, read in full, citing Tobias 1976). A 1979 review of studies with pupils with disabilities found only four significant crossovers and judged the concept "nonvalidated" (abstract only).
- *The 2025 verdict.* A methods paper by researchers of the expertise-reversal effect writes: "The finding that treatment effects depend on learners' level of domain expertise is perhaps the only instance of differential effectiveness that tends to generalize across different subjects, age groups, and learning outcomes" (Edelsbrunner et al. 2025, read in part, section 1). It also warns that ceiling effects can create or hide interactions.
- *The best crossover with a cognitive trait.* In a randomised trial with 243 at-risk fourth graders over 12 weeks, working memory decided which five-minute supplement to fraction teaching helped: at the 10th percentile of working memory the conceptual version was better (effect 0.61), at the 90th the fluency version (0.52). The authors call it a "dramatic illustration" that needs "corroborating studies", and note that the conceptual advantage held for "only a small proportion" of children (Fuchs et al. 2014, read in part). The same group's next trial found working memory moderating a different contrast (Fuchs et al. 2016, abstract only). No independent replication was found.
- *The one line close to proof.* Stanford students with high scores on a short analytical-reasoning subscale gained on transfer problems after a logic course taught with diagrams and sentences (Hyperproof) and lost after a purely syntactic course (interaction F(1, 26) = 9.45). The study had 35 completers in two intact classes, no random assignment, and dropout of 27% and 41%; the low scorers' reversal was not tested (Stenning, Cox and Oberlander 1995, read in part). A one-hour lesson on syllogisms with 17 Edinburgh students found the same subscale crossing diagrammatic (Euler circles) against sentential teaching, with several splits tried (Monaghan 2000, thesis, read in part). A Gothenburg follow-up had no second method, so no interaction could be tested (Monaghan et al. 1999, read in part), and its authors note that such results have "often failed to replicate from task to task". The 1995 authors drew a different conclusion from routing: they "tend towards the view that students should be encouraged to broaden their representational repertoires".
- *Adult training.* A meta-analysis of interactions between general cognitive ability and how structured training is concluded: "small ATIs exist but ... the effects vary in size and nature depending on the criterion ... it is not worthwhile to tailor the structure of training based on trainees' general cognitive ability" (Kowollik 2009, dissertation, read in part). Personality interactions are in P10.
- *Other traits named in reviews.* Low working memory learners were hurt more by irrelevant pictures and high working memory learners not at all, an ordinal pattern (Sanchez and Wiley 2006, known only from Sana and Fenesi 2025). Low-spatial learners were helped more by dynamic and three-dimensional pictures, with differences "less pronounced" for high-spatial learners and no reported cost to them, an ordinal pattern (Höffler 2010 meta-analysis of 27 experiments, abstract only, plus Kühl et al. 2022's account). Shifting ability and fluid intelligence, not working memory, reduced the benefit of worked examples for 76 undergraduates (Schwaighofer et al. 2016, abstract only; ordinal or crossover not stated).
- Declared learning styles, the oldest proposal, have no support in adequate tests (known from the field O report, O6: Pashler et al. 2008; Clinton-Lisell and Litzinger 2024; Rogowsky et al. 2015, 2020).

**What it means for Archē.** The rules that choose a proof, an explanation or an order (Q44, Q59, Q128, Q140) should read present knowledge. No cognitive trait has earned a routing rule. Where a trait moderates in an ordinal way, one default that serves the weaker learner costs the stronger little, unless the support is of the expertise-reversal kind (P2). This supports H22 as written (a profile of present knowledge) and goes against extending the profile with a measured cognitive trait to steer teaching (Q128 option d). The absence is not proof that no trait matters: the tests were small, short and far from proof.

**Confidence.** Medium-high that no trait other than knowledge is established as a routing key. Low that none exists.

[C-review, C, T; pupils (at-risk fourth graders), undergraduates (not maths: logic, linguistics, statistics), other: adult trainees, other: pupils with disabilities; H16, H22, H23, Q44, Q59, Q128, Q140; Driscoll 1987, Edelsbrunner 2025, Fuchs 2014, Fuchs 2016, Stenning 1995, Monaghan 1999, Monaghan 2000, Kowollik 2009, Sana–Fenesi 2025, Höffler 2010, Schwaighofer 2016, EJ204370 (1979); field O report for learning styles]

### P2. Routing on present knowledge beat fixed sequences in tutors, for pupils learning procedures

**What was found.**

- *Adaptive fading of worked examples in a geometry tutor.* Worked-out steps were withdrawn when a knowledge-tracing estimate of the pupil's mastery of each theorem passed .7, and returned when it fell below .5. In a laboratory study with 57 German pupils in grades 9 and 10 (two sessions a week apart), adaptive fading beat the pooled fixed-fading and problem-solving conditions on transfer (52% against 41%, η² = .09; a week later 49% against 38%, η² = .08); adaptive against fixed alone was not tested. In a classroom study (51 US ninth graders, three weeks, heavy attrition), adaptive fading did not differ from the others on the immediate test and beat only plain problem solving on the delayed test (d = .91); the authors suggest "the fixed fading procedure was already near optimal" (Salden, Aleven, Renkl and Schwonke 2008, conference version read in full). The later journal abstract claims "adaptive fading over fixed fading over problem solving" in both experiments (Salden et al. 2010, abstract only; full text not obtained, so it is unknown whether it re-analysed the data).
- *Rapid knowledge probes in an algebra tutor.* Instruction tailored by short probes of what the learner could do next beat the same instruction given to a yoked partner (Kalyuga and Sweller 2005, abstract only). One account gives effect sizes 0.55 on knowledge gains and 0.69 on efficiency (Kalyuga 2007, read in part); another calls the knowledge result "marginally significant" (Shareghi Najar, Mitrovic and McLaren 2015). An earlier tailored-against-yoked study gave 0.46 on knowledge gains (Kalyuga and Sweller 2004, Experiment 4, as reported by Kalyuga 2007). The probe correlated up to .92 with a full test and took a fifth to two-fifths of the time (Kalyuga and Sweller 2004, abstract only; grades 9–10).
- *Adaptive choice of examples and problems for undergraduates.* In one 100-minute session of database queries, 46 New Zealand undergraduates were randomised to a fixed alternation of worked examples and problems or to a selector that chose an example, a faded example or a problem from how much help the learner had needed. The adaptive group gained more (normalised gain 73% against 56%, d = 0.75) in less time (59 against 74 minutes), and saw far fewer examples (Shareghi Najar, Mitrovic and McLaren 2015, read in full). Another adaptive selector matched a fixed sequence in learning with fewer activities (2020 study, abstract only).
- A meta-analysis of 30 adaptive-training publications in a military context found that adapting difficulty helped most, then adaptive scaffolding, then remediation (Fraulini et al. 2024, abstract only).
- Able pupils accelerated by attainment outperformed same-age peers (g = 0.70) and did not differ from the older peers they joined (g = 0.09) (Steenbergen-Hu, Makel and Olszewski-Kubilius 2016, read in part from a mirror copy). Placement here is by attainment, so this is routing on present knowledge.
- The general pattern, that help which aids newcomers can hinder knowledgeable learners, is known from the field A and O reports (A7, O6: Tetzlaff et al. 2025, 60 experiments).

**What it means for Archē.** The one variable with direct evidence that routing on it beats a fixed sequence is present knowledge, measured by short probes or read from work. This is H22's premise, and it argues for a lesson computed for each learner (P5 as a proposal) whose support thins as the record shows knowledge. The gain over a good fixed sequence may sometimes be in time rather than in learning (the 2020 selector).

**Confidence.** Medium on direction; low on size, since the studies are small, short and in two cases weaker in their full text than in their abstracts; nothing on proofs or adults studying for years.

[C, C-review; pupils (geometry, algebra), undergraduates (not maths: databases), other: military trainees; H16, H17, H22, H23, proposal P5, Q140; Salden 2008, 2010, Kalyuga–Sweller 2004, 2005, Kalyuga 2007, Shareghi Najar–Mitrovic–McLaren 2015, EJ1248039 (2020), Fraulini 2024, Steenbergen-Hu 2016; field A and O reports for Tetzlaff 2025]

### P3. Learners differ far more in where they start than in how fast they learn per practice opportunity; the "equal speed" estimate is fragile

**What was found.**

- Across 27 datasets from tutors and online courses (6,946 learners, 1.3 million observations; 16 in mathematics; 11 at college level), a learner in the bottom half of initial knowledge needed about 13.1 practice opportunities to reach 80% mastery of a component, against 3.7 for the top half. By learning rate, the slower half needed about 7.9 opportunities and the faster half 6.9. The spread of the per-student rate (median standard deviation 0.015 log odds) was far smaller than the spread between components (0.102). Mathematics showed less rate variation than language (Koedinger, Carvalho, Liu and McLaughlin 2023, read in part: whole main text, supplement not read). The authors add that "learning opportunities are much more predictive of learning outcomes than calendar time". All items were "selected responses or short constructed responses that are automatically scored".
- Two replications agree: in about 15,000 school pupils on MATHia geometry (Simpson, Norberg and Fancsali 2024, read in part), and in 7,161 users of a test-preparation app (a 2026 preprint by the company's own staff, read in part; its components were unique to each learner, so learner and component effects could not be separated).
- A 2026 reanalysis of 26 of the 27 datasets found the estimate of rate spread "inflates by a median of 118%" when each learner's practice on a component is cut at ten attempts, and is several times larger when short and long sequences are fitted apart. Mastery-based tutors stop faster learners earlier, so "comparing such slopes across students mixes information about how fast learners improve with information about how long they kept practicing". The authors say plainly that their results "do not establish that students learn at substantially different rates" (Lee et al. 2026, read in full).
- Per-student parameters in knowledge tracing changed predictions little on unseen learners (Yudelson, Koedinger and Gordon 2013, read in full: RMSE 0.3627 against 0.3612). Fitted to each learner's own data after the fact, they implied that over 50 of 265 pupils got twice the practice they needed; the fits were in-sample, about 70 attempts per learner, with no validation, and the authors ask "how long a diagnostic period is required" (Lee and Brunskill 2012, read in full). Per-learner estimates "do not directly transfer well from one tutor lesson to another" (Eagle et al. 2016, abstract only).
- Among healthy adults learning Lithuanian–English word pairs, a learning-efficiency score was "reliable" over 30 hours (281 adults) and over three years (46) (Zerr et al. 2018, abstract only). A summarising fetch of the full text gave retest correlations of about .68 and .70; these figures were not checked against the text. Quick learners also forgot less. That is a trait in the sense of step 1, on a task far from mathematics practice, and no teaching choice was varied.
- Mastery learning did not shrink differences in time to mastery (Arlin 1984, abstract only), against Bloom's claim, which Koedinger et al. note was never tested.

**What it means for Archē.** For Q46, hours differ between learners mostly because of what they already hold, which H22 tracks. A route's estimate can be built as practice opportunities per unit (authored, later pooled) times what the learner still lacks, then minutes per opportunity. Any per-learner speed multiplier should start at one and move only slowly as the learner's own record grows (I). Because Archē's learners choose how long to work on a unit (H19), a speed estimated from Archē's logs would carry the same confound as the tutors' logs: speed mixed with persistence (I). Nothing here concerns proofs, whose "opportunities" are not short scored items.

**Confidence.** Medium that a speed trait should not drive estimates at the start. Low on the size of real rate differences, and on anything for proofs.

[O (secondary modelling of logs); pupils, undergraduates (mixed subjects), other: users of a test-preparation app, other: healthy adults (paired associates); H16, H19, H22, H23, proposal P7, Q46, Q109; Koedinger 2023, Simpson 2024, Beauchesne 2026, Lee 2026, Yudelson 2013, Lee–Brunskill 2012, Eagle 2016, Zerr 2018, Arlin 1984]

### P4. For forgetting, what the unit is matters more than who the learner is; a person's forgetting rate is stable only within one kind of material

**What was found.**

- An adaptive fact-learning system estimates a forgetting rate for each learner and item. Over three weekly sessions, a learner's mean rate for vocabulary was stable (correlations 0.76 to 0.86), but correlated only 0.38 to 0.63 across kinds of material (vocabulary, maps, biology), and the authors write that "preserving estimated rates of forgetting between study sessions of different types of material is more complicated" (Sense, Behrens, Meijer and van Rijn 2016, read in full; 67 psychology undergraduates).
- Working memory capacity and general cognitive ability did not predict the forgetting rate; the rates estimated during learning did predict delayed recall (Sense, Meijer and van Rijn 2018, read in part; 66 undergraduates; the null is inconclusive).
- In logs of about 140,000 Dutch secondary pupils learning vocabulary, predictions based on the fact's difficulty ("what") generally beat those based on the learner's ability ("who"), and adding the learner did not improve the forgetting prediction beyond the fact (van der Velde, Sense, Borst and van Rijn 2024, read in part; a simulation on logs, no learning outcome measured). In a preregistered experiment, fact-level and learner-level starting estimates improved accuracy during learning by about 7 points, but no condition changed the delayed test (van der Velde et al. 2021, read in part).
- Personalised review in a grade-8 Spanish course (179 pupils, one semester) beat massed study by 16.5% and a one-size spacing scheme by 10.0% on a test 28 days after the course (d = 0.88 against generic spacing). The model combined item difficulty, learner ability and study history, and the authors "acknowledge that our design confounded personalization and the coarse temporal distribution of review": review gaps averaged 4.7 days against 1.7 for the generic scheme (Lindsey, Shroyer, Pashler and Mozer 2014, main text read in full from the online-first copy; supplement not obtained). The main text reports no version of the scheduler without the learner-ability term; its one ablation removes study-history terms.
- Duolingo's half-life model has no per-learner parameter, only per-word and per-history features, and its trials measured return the next day, not learning (Settles and Meeder 2016, read in part).

**What it means for Archē.** For H23 (prevent un-learning) and Q67, Q78: schedule review from the unit's kind and the learner's history on that unit. If a per-learner forgetting rate is ever kept, keep it per kind of unit (definition, statement, proof, technique), never as one global trait, and do not seed it from a cognitive test at entry (I). Whether any of this holds for proofs and techniques is unknown: every study here used facts, words or maps.

**Confidence.** Medium for verbal facts. Unknown for proofs.

[O, C; undergraduates (not maths: psychology), pupils, other: Duolingo users; H17, H22, H23, Q67, Q78, Q109; Sense 2016, Sense 2018, van der Velde 2021, 2024, Lindsey 2014, Settles–Meeder 2016, Tabibian 2019]

### P5. The personalisation with evidence rests on data pooled across learners, which Archē may lack

**What was found.**

- The review scheduler that beat generic spacing (P4) was "fundamentally data driven, leveraging the large volume of quantitative data", and its authors call this leverage "critical to obtaining accurate predictions" (Lindsey et al. 2014).
- The largest cold-start evaluation made predictions only where a fact had been seen by at least 30 learners, and found no gain from more data above that floor; below 30 was not tested (van der Velde et al. 2024).
- Where each learner's components were unique, learner and component effects could not be separated (Beauchesne et al. 2026, the app study in P3).
- In 247 online courses with 269,169 learners, a personalised policy learned by machine learning gave 13.38% completion, against 12.81% with no intervention and 13.08% with random assignment, not a significant gain. A benefit earlier found for "committed" learners did not replicate (3.9 points, then 0.19 and −0.23) (Kizilcec et al. 2020, read in part). The interventions were motivational prompts, not teaching choices.

**What it means for Archē.** For Q109, forbidding pooled estimation would discard most of the personalisation that has evidence. With few learners per unit, the fallback is authored priors per kind of unit plus each learner's own record (Q109 option a); how much that costs is untested. Pooled data in these systems set starting estimates; they rank no learner and show no learner anyone else. Whether that is a "comparison" under proposal P1 is for the owner to rule (I). A trait score normed against other people would be a comparison in the plain sense, which is one more reason against holding one.

**Confidence.** Medium that the evidenced mechanisms depend on pooled data; nothing on Archē-scale numbers.

[O, C; pupils, other: Duolingo users, other: adult online learners (MOOCs); H16, H22, H23, proposal P1, proposal P7, Q77, Q109; Lindsey 2014, van der Velde 2024, Beauchesne 2026, Kizilcec 2020]

### P6. Prover habits are real at every level studied, but none is shown stable across areas of mathematics, and no typology was tested as a rule for teaching

**What was found.**

- *Habits exist.* In a US transition-to-proof course, of 11 successful students six used examples across tasks, four never referred to an example, and one was mixed (Alcock and Weber 2010, read in part). In first-year real analysis at Warwick, some students "give meaning" to definitions from earlier images and others "extract meaning" by formal deduction; "both routes may be successful or unsuccessful" (Pinto and Tall 1999, read in full; three and three of eleven interviewed, by a later account). Among 14 undergraduates, semantic proof attempts (built on intuitive representations) were the rarest kind: 17 of 120 in real analysis, against 48 procedural and 28 syntactic (Weber 2004, read in part). Doctoral students differed (one considered 28 examples over seven conjectures, another 9) (Alcock and Inglis 2008, read in part). Mathematicians report different styles (Burton 1999 and 2004, abstract and accounts only; Hadamard 1945, known only from accounts).
- *But not shown stable across areas.* Within one first-year analysis course, students were "reliably" visual or non-visual (Alcock 2001, below). Across areas the evidence is thinner. One advanced student would have been labelled syntactic from linear algebra tasks and semantic from calculus tasks; the authors question "the stability of classifications made by previous researchers on the basis of students' performance in a small number of tasks in a single mathematical domain" (Mejía-Ramos, Weber and Fuller 2015, read in part). In 130 adults retested after 45 weeks, imagery-style questionnaire scores were stable (r = .82 spatial, .72 object), but only 56% kept the same type label, and a strategy score taken from mathematics problems had r = .28 (Chabris et al., preprint 2017, read in part). Whether reasoning strategy is "consistent ... across long periods of time remains an open empirical question" (Alcock and Inglis 2008). The authors of the transition-course study think a habit may come from "one success early on" with a strategy.
- *No routing test.* No study found tests a prover typology (semantic or syntactic, visual or non-visual, giving or extracting meaning) as a rule for teaching in university mathematics. Pinto and Tall alone suggest that "it may not always be possible to deal with different student approaches within a single teaching method"; the others recommend teaching the link between examples and formal argument to everyone and prompting the move each student does not make (Alcock and Weber 2010). At school level, the best teachers for visualisers were judged to be those who used pictures but "stressed abstraction and generalisation" (Presmeg 1986, read in full; 54 visualisers, no non-visual group).
- *The largest study of visual and non-visual reasoners in analysis.* Eighteen first-year real-analysis students were interviewed five times in one term; "with a small number of notable exceptions ... students in the study are reliably either visual or nonvisual in their reasoning", and a redesigned course "did not alter the students' predispositions" though they acquired "at least some of the habits of logical and formal understanding". The author's conclusion is that "almost everyone would benefit from learning the skills of the opposite group" (Alcock 2001, the thesis behind Alcock and Simpson 2004 and 2005, read in part; the journal papers themselves were not obtained). Later the authors wrote that they use both kinds of strategy in lectures, but "for every student who says 'oh, I understand it now!' there is another who claims an aversion to any kind of diagram" (Alcock and Simpson 2009, read in part).
- *Visual style outside proof.* In a one-hour biology lesson with 197 students, visual cognitive style went with better learning from static pictures with written text and worse from animation with written text, a crossing pattern resting on a three-way interaction at p = .049, with no simple-slope tests (Koć-Januchta et al. 2019, abstract only; the thesis-chapter version read in full). An earlier study by the same group found an ordinal pattern, and a meta-analysis on spatial ability found low-spatial learners helped by dynamic and three-dimensional pictures without reported cost to the high-spatial (Höffler, Prechtl and Nerdel 2010 and Höffler 2010, abstracts and a later account). Their review found matching cognitive style to visual or verbal methods unsupported elsewhere (Massa and Mayer, known from Höffler et al. 2017).
- *Imagery.* People without visual imagery (aphantasia) were more often in computing, mathematics and science jobs than people with very vivid imagery (20.8% against 11.5%, self-selected sample; Zeman et al. 2020, read in part from the preprint). Aphantasia did not lower mental rotation scores (Crowder 2018, abstract only), and in 450 undergraduates imagery vividness did not predict study approach or teaching preferred (Cavazos et al. 2025, read in part). No study tests whether vividness changes which explanation helps.
- *Autism.* Diagnoses were about seven times more frequent among Cambridge mathematics undergraduates than controls (1.85% against 0.24%; Baron-Cohen et al. 2007, abstract only). Nothing ties this to a teaching choice.

**What it means for Archē.** For Q29, Q128 and H20: a "leaning" is real enough to watch, but should be computed from free choices within one area and over a recent window, not stored as a type. No declared or questionnaire style should be held as a global trait, and no health or imagery datum is justified by this evidence. Some learners will have no visual imagery and still do mathematics, so a unit whose only explanation is a picture needs a non-pictorial route (H5) (I, untested).

**Confidence.** Medium that habits exist and that no typology is tested as a teaching rule. Low on stability across areas and years (one counter-case, one adult questionnaire study, one term-long study within one course, no longitudinal study of provers).

[O, T, C; undergraduates (maths), graduate students (maths), mathematicians, pupils, undergraduates (not maths: biology), other: adult online participants, other: self-selected adults (imagery); H5, H20, H22, Q29, Q41, Q128; Alcock 2001, Alcock–Simpson 2004, 2005, 2009, Höffler–Prechtl–Nerdel 2010, Höffler 2010, Alcock–Weber 2010, Pinto–Tall 1999, 2002, Weber 2004, Alcock–Inglis 2008, Burton 1999, 2004, Mejía-Ramos 2015, Chabris 2017, Presmeg 1986, Koć-Januchta 2019, Höffler 2017, Zeman 2020, Crowder 2018, Cavazos 2025, Baron-Cohen 2007]

### P7. Pushing against a learner's habit was never tested; a generic push towards expert reading worked, and a generic push towards examples did not

**What was found.**

- Self-explanation training, 15 to 20 minutes of generic instruction in explaining each line of a proof to oneself, raised proof comprehension (d = 0.95 in a laboratory study with 76 mathematics undergraduates; d = 0.41 in a lecture course of 107, 0.35 twenty days later). Its benefit did not differ detectably by year of study (p > .2, with cells of 9 to 16). It also raised readers' eye movements between lines, the pattern mathematicians show (Hodds, Alcock and Inglis 2014, read in part).
- Asking 53 mathematics undergraduates to generate examples before proving did not help their proofs (d = −0.13, 95% interval −0.66 to 0.42); no analysis by habit was made (Iannone et al. 2011, read in part).
- Two mathematicians teaching the same transition course pushed habits in opposite directions, one away from syntax and one towards it; neither reported outcomes (Alcock 2009, read in full).
- Teaching Pólya's heuristics explicitly "generally" failed in the 1970s and 1980s (as reported by Weber 2015, read in part).

**What it means for Archē.** For Q29: showing alternatives plus a prompt for the move the learner does not make (to try an instance; to state the general step) is consistent with the evidence and the researchers' advice; removing a preferred technique (Q29 option c) has no test. A one-time training in reading proofs has controlled support for undergraduates. H20's "widens their repertoire" is consistent with this evidence but untested as a rule keyed to a habit.

**Confidence.** Medium for generic self-explanation training with undergraduates and short proofs. Low for anything keyed to a habit.

[C, O, T; undergraduates (maths), mathematicians; H19, H20, H23, Q29; Hodds 2014, Iannone 2011, Alcock 2009, Weber 2015]

### P8. What learners prefer, or believe helps them, is a poor guide to what does

**What was found.**

- Physics undergraduates taught actively learned more and felt they learned less than when lectured, and preferred the lecture (standardised effects −0.56 on feeling of learning, +0.46 on the test; 149 students; Deslauriers et al. 2019, read in part).
- A review of ATI studies reports that "students tend to like the instructional method from which they learn the least", with abler students preferring more structure but learning best from less (Clark 1980 and 1982, abstracts only; they name no studies and give no statistics).
- Of older adults (mean age 77), 75% judged massed study best for learning painters' styles after a test in which spacing had worked better; of young adults, 56% (Kornell, Castel, Eich and Bjork 2010, read in part).
- A mathematician's account of how she reads proofs did not match her eye movements (Inglis and Alcock 2012, read in part).
- In the one matched-preference test found, 42 students learning from spoken or written text, those preferring visual text did better with it, while the others did about equally in both (Lehmann and Seufert 2020, read in part); it is small, and the authors and their abstract describe the interaction differently.
- No study tested whether one person's stated preference predicts that person's best method.

**What it means for Archē.** For Q128 (options b and c) and Q59 (option d): declared or observed preferences may decide what is offered first, as the learner's choice under H19, but should not be read as evidence of what helps, and a lesson rule should not silently follow them. This sharpens H19: choice of *what* to study is not shown harmful; choice of *how* (massing, rereading) can be.

**Confidence.** Medium for the group-level gap between preference and benefit. Low on the individual level.

[C, O, T; undergraduates (not maths: physics, psychology), mathematicians, other: older adults; H19, H22, Q59, Q128; Deslauriers 2019, Clark 1980, Kornell 2010, Inglis–Alcock 2012, Lehmann–Seufert 2020]

### P9. Harmonious and obsessive passion cannot be told apart from study time, relate about equally to deliberate practice, and do not change which teaching works

This answers the question field I passed on: whether a platform can tell the two passions apart without a score.

**What was found.**

- *The model.* Harmonious passion is a loved activity freely fitted into a life; obsessive passion is one the person feels unable to stop. Two short questionnaire scales measure them (internal consistency .71 to .92 across four studies; Vallerand et al. 2003, read in full). Retest stability is reported in the .80s over four to six weeks (Rousseau et al. 2002, known only from Vallerand 2012) and .53 to .90 over three to twelve months (known only from Cheyroux et al. 2025).
- *Time does not separate them.* Recreational cyclists who later rode through winter scored higher on obsessive passion six months before (4.47 against 2.83) but had ridden the same hours in summer (9.71 against 9.64 a week; 59 cyclists, 17 of them winter riders; Vallerand et al. 2003). Across studies, hours correlated weakly with obsessive passion (.22) and hardly with harmonious (.08) (Curran et al. 2015 meta-analysis, 94 studies, read in part).
- *What separates them is self-reported or shows at a cost.* Conflict with the rest of life (obsessive .32, harmonious −.16), rumination (.40 against .04) and dependence (.67 against .30) (Curran et al. 2015); continuing when the activity has turned harmful (self-excluded against other gamblers, Vallerand et al. 2003).
- *Both go with deliberate practice.* Deliberate practice correlated .39 with harmonious and .33 with obsessive passion, not significantly different; objective performance about .10 with each. Harmonious passion went more with mastery goals, obsessive with performance-avoidance goals (Curran et al. 2015). Almost all the evidence is cross-sectional, mostly from sport and the arts.
- *The environment may shift the mix.* Autonomy over which activity and when is the proposed route to harmonious passion (Vallerand 2012, citing Mageau et al. 2009, not read). In fitness-app users, recognition features went with obsessive passion and community reciprocity with harmonious (Whelan and Clohessy 2020, abstract only; cross-sectional). One randomised trial raised harmonious work passion in nurses (El-Gazar et al. 2023, abstract only).
- No study crosses passion type with any teaching or scheduling choice.

**What it means for Archē.** No passion score should steer a path: it fails steps 2 and 3, and the logs Archē keeps would not reveal it. Long hours are not a warning sign by themselves. What could matter is the learner's life over years, which is a matter of design: autonomy over what and when (H19), and no recognition, points or streaks (proposal P1), both consistent with the weak correlational evidence. Watching logs for signs of compulsion would be surveillance that proposal P1's spirit may not allow; asking, if ever, would be voluntary (I).

**Confidence.** Medium that no routing evidence exists and that hours do not separate the passions (one small study plus pooled correlations). Low on the design evidence.

[O (cross-sectional and prospective), C-review of correlational studies, C (one trial, abstract only); other: adults in leisure activities (cyclists, gamblers), undergraduates (not maths), other: nurses, other: fitness-app users; H13, H19, H22, proposal P1, proposal P7, Q81; Vallerand 2003, 2012, Curran 2015, Stoeber 2011, Cheyroux 2025, Whelan–Clohessy 2020, El-Gazar 2023, Przybylski 2009]

### P10. Personality and curiosity predict learning but were not shown to change its best form; age does not reverse spacing

**What was found.**

- *Predictors.* Conscientiousness relates to academic performance (d = .46), openness weakly (d = .24) (Poropat 2009 meta-analysis, read in part); need for cognition r = .20 (Liu and Nesbit 2024, abstract only); curiosity is called a "third pillar" beside intelligence and effort (von Stumm et al. 2011, abstract only). For adults learning a new domain on their own, prior knowledge and crystallised ability predicted what they learned (Beier and Ackerman 2005; Ackerman and Beier 2006, abstracts only; adults aged 18 to 69). Ackerman holds that for adults "the content of the intellect is at least as important as the processes of intellect" (Ackerman 1996, read in full).
- *Interactions in adult training.* Trainees higher in openness and extraversion did better with more learner control, and those lower did better with less, a crossover (Orvis et al. 2011, abstract only). More open and abler trainees benefited more from being encouraged to make errors (Gully et al. 2002, abstract only; form not stated). A later thesis calls such interactions "elusive" in that line of work (Kalinoski 2009, read in part).
- *Intention.* Learners in online courses who enrolled "for fun and challenge" did more of the work (Kizilcec and Schneider 2015, read in part; 71,475 learners), but routing by stated intention did not pay (P5).
- *Age.* Spacing helped older adults (mean age 77) as much as young ones, for both memory and learning categories (Kornell et al. 2010); older adults gained more from longer gaps, and repeated massed testing helped only the young (Maddox and Balota 2015, read in part; word pairs). Knowledge-based learning holds up with age (Beier and Ackerman 2005, abstract only).
- *Mathematics anxiety.* The few interactions found are in children (timed against untimed testing) or in one 80-person session (expressive writing narrowed the gap; Park, Ramirez and Beilock 2014, abstract only); none bears on Archē's untimed study.

**What it means for Archē.** These traits support H22's knowledge-first profile: they predict who learns more, not which teaching works. If the openness-by-learner-control crossover holds, it bears on how much a computed default imposes (H14, H19, Q51); H19 already offers control beside a default, but nothing shows that open learners take more control when offered. No age-based route is supported; if anything, older learners should not get shorter review gaps.

**Confidence.** Medium that main effects dominate. Low on the two adult-training interactions (abstracts only, short tasks).

[C-review of correlational studies, C, O, T; undergraduates and other students (mixed), other: adult trainees, other: adults aged 18 to 69, other: adult online learners, other: older adults; H14, H19, H22, H23, Q51, Q128; Poropat 2009, Liu–Nesbit 2024, von Stumm 2011, Beier–Ackerman 2005, Ackerman–Beier 2006, Ackerman 1996, Orvis 2011, Gully 2002, Kalinoski 2009, Kizilcec–Schneider 2015, Kornell 2010, Maddox–Balota 2015, Caviola 2017, Park–Ramirez–Beilock 2014]

### P11. "Proof experience" is part of present knowledge; that stated warrants help weak readers and hinder strong ones is untested

**What was found.**

- Mathematicians moved their eyes between lines of a proof more than first-year students (23% against 18% of movements, d = 0.82) and sought warrants more where one was needed (14.9 more sequences against 5.0) (Inglis and Alcock 2012, read in part; 12 mathematicians, 18 undergraduates). These are group differences, not a measure of one person.
- The same authors predict that "a level of detail that would be helpful for less successful students may be distracting and disruptive for more successful students" and call for research. Among the 50 works citing them that mention warrants, no title reads as a test of this (search snippet only, titles scanned).
- Self-explanation training moved undergraduates' reading towards the mathematicians' pattern (P7), so the reading habit is learned.
- Studying advanced mathematics at school went with changes in conditional reasoning, while need for cognition did not change (Attridge and Inglis 2013, read in part; 124 pupils aged 15 and over).
- The only reliability figures found for a proof-comprehension test are split-half .64 to .73 (Hodds et al. 2014), test-level, not a per-person measure of experience.

**What it means for Archē.** For Q41 and Q140: proof experience belongs in the profile as knowledge of proof techniques and reading moves, read from work, as H22 already proposes; it is not a gate and not a trait. How many warrants an explanation states could follow it, once a prototype tests the predicted reversal. This agrees with field O's answer to Q41.

**Confidence.** Low to medium.

[O, C, T; undergraduates (maths), mathematicians, pupils; H12, H15, H22, H23, Q41, Q140; Inglis–Alcock 2012, Hodds 2014, Attridge–Inglis 2013]

## 3. Where field P meets field O

Field O asks how steeply a learner should climb from examples to general statements. If profiles mattered, the steepness might have no single answer. Five points.

1. **The steepness may differ between learners, but the variable known to set it is present knowledge, not a type.** Help that serves newcomers costs the knowledgeable (field O, O6; field A, A7), and routing on knowledge beat fixed sequences (**P2**). No trait other than knowledge has a replicated crossover with any teaching choice (**P1**), and none with the order of examples and general statements in particular. So the steepness can be computed from the profile without new kinds of data (I).
2. **Field O's lead, Siler and Willows (2014), could not be obtained, not even its abstract** (flagged in section 8). Four works that cite it say only that a lesson on modular arithmetic with concrete but relevant details gave better performance, or "greater generalization", than an abstract one. None of them names the individual difference the study examined, so this report states no trait or interaction for it.
3. **Field O's lead on Hyperproof was read in part** (**P1**). The interaction with diagrammatic against sentential logic teaching rests on one quasi-experiment with 35 completers and one hour-long study with 17, and its authors chose to widen every student's repertoire rather than route.
4. **Field O asked whether an adult's habitual route (example-led or definition-led) predicts which presentation helps them.** A tendency to seek rules rather than memorise examples is measurable across laboratory tasks and separate from working memory (Herzog and Goldwater 2025, read in part; 96 adult crowd workers), and predicts transfer (McDaniel et al. 2014, abstract only). When the strategy was *instructed*, blocked examples tended to help rule-seekers and interleaved examples helped memorisers (Little and Nepangue 2025, read in part; 201 adults, artificial categories; one simple effect significant in each experiment). No study crosses the *measured* tendency with the order of examples, and its authors note that prompts "can seemingly flip" it and that learners revert when scaffolds go. Among provers the habit is real but unstable across areas (**P6**). The evidence points to prompting the missing move (**P7**), not to separate routes.
5. **Field O asked whether proof experience should set how many warrants an explanation states.** It is part of present knowledge (**P11**), and the predicted reversal is untested.

What follows for the two reports together: a single default climb, adjusted by present knowledge, with every learner prompted to connect instance and statement (field O, O2 and O9), is the best-supported design; a set of routes by type is not supported (I).

[C, O, I; see P1, P2, P6, P7, P11; Herzog–Goldwater 2025, McDaniel 2014, Little–Nepangue 2025; H14, H16, H20, H22, Q55, Q128]

## 4. What the findings say about each hypothesis

| Hypothesis | Verdict from this field | Findings |
|---|---|---|
| H5 many explanations, each with prerequisites | Sharpens: a pictorial explanation needs a non-pictorial companion for learners without imagery (inference) | P6 |
| H12 start where proofs begin | Touches: proof experience is knowledge, not a threshold trait | P11 |
| H13 nothing completed | Consistent: acceleration evidence supports no lock-step | P2, P3 |
| H14 any unit at any time | Consistent; one unreplicated crossover (openness × learner control) bears on how much a default imposes | P10 |
| H16 computed curricula | Supported where computed from present knowledge; nothing supports computing from a trait | P1, P2, P3 |
| H17 thicken before extend | Touches: review schedule by unit kind | P4 |
| H19 learner chooses | Sharpened, not refuted: choice of what is not shown harmful; preferences about how are a poor guide | P8, P9, P10 |
| H20 notices what the learner leans on and widens | Consistent, untested as a rule keyed to a habit; a leaning must be read per area and period | P6, P7 |
| H22 profile of present knowledge | **Supported as written** (knowledge, with stated confidence). **Against** any reading that adds a cognitive type, style, passion or health datum to steer teaching, and against an entrance examination of traits rather than knowledge | P1, P2, P3, P4, P6, P9, P10 |
| H23 one engine reads the profile | Supported; schedules for review should key on unit kind and history | P2, P4 |
| Proposal P1 no comparison | Open: pooled estimates rank no one; whether they count as comparison is a ruling. A normed trait score would be a comparison | P5 |
| Proposal P2 profile from ordinary work | Consistent: the variables with evidence are read from work | P3, P4, P6 |
| Proposal P5 computed lesson | Supported in direction by knowledge-based routing | P2 |
| Proposal P7 hours out of daily view | Touches: hours mostly differ by present knowledge | P3 |

## 5. The case study's questions

None of the nine questions routed to field P blocks the design. Three blocking questions routed elsewhere are touched.

| Question | Verdict | Evidence |
|---|---|---|
| Q29 What is "leaning on" a technique; push against it? | Answers in part | A leaning is observable but unstable across areas; compute it within one area and a window (P6). Pushing against a habit was never tested; prompting the unused move and generic proof-reading training are supported; removing the preferred technique (option c) is untested (P7). |
| Q41 Non-logical prerequisites: gates, advice or profile? | Answers in part | Proof experience is part of present knowledge, not a gate or a trait (P11); no trait passes the test (P1). Agrees with field O. |
| Q46 Where do estimated hours come from? | Answers in part | Hours differ mostly by starting knowledge, not speed (P3); estimate as pooled or authored opportunities per unit times what the learner lacks; per-learner speed estimated from logs is confounded with persistence. Minutes per opportunity for proofs: no evidence. |
| Q55 Concrete before general, and does it differ between learners? | Answers in part (the "between learners" half) | Differences by knowledge are supported; by type, not (P1, section 3). The order itself is field O's. |
| Q59 Which explanation first; for a reader with no profile? | Touches | Choose by knowledge; with no profile, the more guided one (field A, A7); learners' picks are a poor guide (P8). |
| Q67 Repeats and spacing of technique practice | Touches | Spacing by unit kind and history (P4); age does not reverse spacing (P10). No evidence on repeat counts. |
| Q109 Enough learners per unit? Pooling a comparison? | Answers in part | The evidenced mechanisms rest on pooled data, with a tested floor of 30 learners per fact; personalised targeting failed even at 269,169 learners; fallback authored priors per unit kind; pooled priors rank no one (P5). The ruling is the owner's. |
| Q128 May the profile hold more than knowledge? | Answers in part (most directly) | Knowledge only, for steering teaching (option a), is the best supported; declared preferences may set what is offered, not how (option b, P8); observed preferences are useful only per area and window (option c, P6); a measured cognitive profile (option d) has no support (P1, P10), and a normed one is a comparison. |
| Q140 Explanation before or after proof; computed per learner? | Touches | "Computed per learner" has support only where it means fading support by knowledge (P2); warrant density by experience untested (P11). |
| Q44 (blocking) Which proof first? | Touches | The rule should read knowledge, not a trait (P1). |
| Q77 (blocking) What is "stated confidence"? | Touches | Calibrated probabilities need pooled data (P5). |
| Q78 (blocking) Review: explicit or implicit? | Touches | Review timing should key on unit kind and history; nothing on proofs (P4). |

## 6. What was left out, and follow-ups

**Left out.**

- Disability and accessibility (dyscalculia, dyslexia, visual impairment, screen readers for mathematics). These change format, not path, and need their own design question.
- Giftedness beyond acceleration, sleep and time of day, and the neuroscience of individual differences.
- Ageing beyond spacing (processing speed, working memory), set aside by the scouting report.
- Personality-matched feedback and tone, and emotions in mathematics beyond anxiety.
- Non-English literature, and books (Cronbach and Snow 1977; Krutetskii 1976; Hadamard 1945; Burton 2004; Candy 1991).

**Follow-ups proposed.**

1. **A prototype experiment, with consent, crossing an observed habit with order** (example-led against definition-led learners; instance first against statement first), on proofs, over weeks. It is the only way to test P6's open question in Archē's population.
2. **A prototype test of the warrant reversal** (P11): the same proof with full and sparse warrants, read by learners whose records differ.
3. **To field G:** how few observations a per-learner parameter needs before it helps, and how a speed estimate can be freed of the stopping confound (P3).
4. **To field A:** whether forgetting rates differ by kind of mathematical unit (definition, statement, proof, technique) (P4).
5. **To the synthesis and the owner:** the ruling on whether pooled priors are a "comparison" under proposal P1 (P5).
6. **A second-wave design question on accessibility** (left out above).
7. **To field I:** passion is a design matter, not a profile field (P9).

## 7. Objections and answers

*To be written after the attack.*

## 8. Sources and how they were read

Labels: **full** = read in full (downloaded, text extracted, all read); **part** = read in part (downloaded, named sections read); **abstract**; **snippet** = search snippet only; **account** = known only from another source's account; **not opened**. FETCH marks a source that matters and could not be read, for the owner to obtain.

### 8.1 Aptitude–treatment interactions and tailoring

| Source | How read | Kind; population |
|---|---|---|
| Driscoll, M. P. (1987). Aptitude-treatment interaction research revisited. AECT convention paper. ERIC ED285532. https://files.eric.ed.gov/fulltext/ED285532.pdf | full (OCR text) | T; none |
| Edelsbrunner, P. A., Tetzlaff, L., et al. (2025). Beyond linear regression: statistically modeling aptitude-treatment interactions. Learning and Individual Differences 124, 102812. https://epub.ub.uni-muenchen.de/130307/1/1-s2.0-S1041608025001888-main.pdf | part (abstract, introduction, 2.1–2.3, conclusion) | T (methods); pupils in a demonstration set |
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
| Kühl, T., et al. (2022). Account of Höffler 2010 (p. 1066). | part | T |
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
| Pashler, H., et al. (2008); Clinton-Lisell, V., & Litzinger, C. (2024); Rogowsky, B. A., et al. (2015, 2020); Tetzlaff, L., et al. (2025); Kalyuga, S. (2007) | account (field O report, O6; field A report, A7) | C, C-review |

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
| Clark, R. E. (1980). Do students enjoy the instructional method from which they learn the least? ERIC ED188601 (paper version of Clark 1982, Educational Psychologist 17(2)) | abstract; FETCH Clark 1982 | C-review (of ATI studies) |
| Lehmann, J., & Seufert, T. (2020). The interaction between text modality and the learner's modality preference. Frontiers in Psychology 10, 2820. | part | C; other: university students, mostly psychology (42) |
| Kirschner, P. A., & van Merriënboer, J. J. G. (2013). Do learners really know best? Educational Psychologist 48. | not obtained; FETCH | T |
| Herzog, & Goldwater (2025). Evidence for rule versus exemplar learning strategies as stable individual differences independent from working memory. Memory & Cognition 54. Europe PMC PMC12864303 | part | O (correlational); other: adult crowd workers (96) |
| McDaniel, M. A., Cahill, M. J., Robbins, M., & Wiener, C. (2014). Individual differences in learning and transfer: stable tendencies for learning exemplars versus abstracting rules. JEP: General 143(2). | abstract | C/O (laboratory) |
| Little, J. L., & Nepangue (2025). Whether interleaving or blocking is more effective for long-term learning depends on one's learning strategy. Behavioral Sciences 15(5), 662. | part | C; other: adults (psychology students and crowd workers, 201) |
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
| Rousseau 2002; Mageau 2009; Bélanger 2013; Gillet 2023; Fernet 2014 | account (Vallerand 2012; Curran 2015; Cheyroux 2025) | various |
| Vallerand, R. J., et al. (2007, 2008) on passion and deliberate practice | not opened; FETCH | O |
| Poropat, A. E. (2009). A meta-analysis of the five-factor model of personality and academic performance. Psychological Bulletin 135(2). | part | C-review of correlational studies; pupils and students |
| Liu, Q., & Nesbit, J. C. (2024). Need for cognition and academic achievement: a meta-analysis. Rev Educ Res 94(2). | abstract | C-review of correlational studies |
| von Stumm, S., Hell, B., & Chamorro-Premuzic, T. (2011). The hungry mind. Perspectives on Psychological Science 6(6). | abstract; FETCH | C-review |
| Ackerman, P. L. (1996). Adult intelligence. PARE 5(8). | full | T |
| Ackerman, P. L. (1996). A theory of adult intellectual development. Intelligence 22(2). | not opened; FETCH | T |
| Ackerman, P. L., & Beier, M. E. (2006); Beier, M. E., & Ackerman, P. L. (2005) | abstract; FETCH | O; other: adults aged 18–69 (141; 199) |
| Orvis, K. A., et al. (2011). E-nabled for e-learning? Human Performance 24(1), 60–78. | abstract; FETCH | C; not stated |
| Gully, S. M., et al. (2002). The impact of error training and individual differences on training outcomes. J Appl Psychol 87(1). | abstract; FETCH | C (181) |
| Kalinoski, Z. T. (2009). Error management training: further tests of mediation and moderation. MS thesis, Wright State. | part | C, T; undergraduates (not maths, 218) |
| Kanfer, R., & Ackerman, P. L. (1989). Motivation and cognitive abilities. J Appl Psychol 74(4). | abstract | C; other: Air Force trainees |
| Kizilcec, R. F., & Schneider, E. (2015). Motivation as a lens to understand online learners. ACM TOCHI 22(2). | part | O; other: adult online learners (71,475) |
| Maddox, G. B., & Balota, D. A. (2015). Retrieval practice and spacing effects in young and older adults. Memory & Cognition 43(5). | part | C; undergraduates, other: older adults |
| Park, D. C., et al. (2014). The Synapse Project. Psychological Science 25(1). | abstract | C; other: older adults |
| Caviola, S., et al. (2017). Stress, time pressure, strategy selection and math anxiety. Frontiers in Psychology 8. | part | T (review) |
| Park, D., Ramirez, G., & Beilock, S. L. (2014). The role of expressive writing in math anxiety. JEP: Applied 20(2). | abstract | C; students (80) |

### 8.6 Searches and failures

Web searches: 18 in the sweep (4, 3, 7 and 4 by strand) and 12 in the gap-fill (6 and 6), none refused. Most finding was done through the OpenAlex, ERIC, Europe PMC, Crossref, Semantic Scholar, OSF and Zenodo interfaces. Publisher pages (PMC article pages, Wiley, Springer, ScienceDirect, ACM, SAGE, the Durham repository) often refused downloads with bot checks. One check of an archived copy was refused by the session's permission rules and not repeated; one later attempt on an archived copy failed in transit. Two sources were seen only through a summarising fetch tool (Zerr et al. 2018's body figures; Shareghi Najar et al. 2016's abstract) and are labelled so.

## 9. How this report was made

*Draft; completed at the end.* One session ran a plan, a sweep workflow of four agents (wf_096bd1dd-14d: presentation and order; pace, schedule and estimates; habits of provers; non-cognitive traits and adults), and a gap-fill workflow of two reading agents (wf_3b6ef05d-73b). Each sweep agent was given the four-step test and the case-study questions of its strand, read field O's and field A's reports only to avoid repeating them, and wrote notes with verbatim quotes and an exact label for how each source was read.
