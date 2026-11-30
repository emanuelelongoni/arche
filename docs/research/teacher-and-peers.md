<!-- STATE
Milestone: draft with gap-fill folded in (30 November 2026, about 21:00 UTC). Session started about 19:25 UTC.
Done: plan; sweep wf_9986de3f-843 (5 agents); critic and gap-fill wf_990c3ba2-844 (4 agents: critic, G1, G2, S6).
Next: push; attack by fresh agents (numbers against raw texts; the opposite case; hypothesis mapping and decisions; case-study table and criteria); corrections; final. Places marked Section 10 lists 142 entries: 21 read in full, 76 read in part, 27 abstract only, 6 search snippet only, 9 known only through another source's account, 3 not read., [ATTACK], [COST] are to be filled.
Agent runs so far: 9.
Source texts live in the session scratchpad; if lost, the URLs are in section 10.
-->

# Teacher and peers report

Ticket #33, design question R, first research wave. Written on 30 November 2026 by an unattended session. The report proposes; the owner decides.

**How to read it.** Section 1 is the summary for the owner. Section 3 is the list the ticket asks for, as one table. Section 4 gives the findings behind it, section 5 applies them to the three decisions the ticket names, and section 6 separates what is known over hours and weeks from what is known over years. Section 7 answers the first case study's questions where they bear on practice with or without other people. Sections 8 to 12 are the record: what only a prototype can settle, what was left out, the sources, the objections of the second agents, and how the report was made.

## 1. Summary for the owner

**What was done.** Nine agents read the evidence on tutoring, explaining, follow-up questions, persistence, solitude, difficulty and being stuck, peers, and mathematicians. Section 10 lists 142 sources (21 read in full, 76 in part, the rest from abstracts or accounts). None studied the fixed audience. The list the ticket asks for is the table in section 3.

**Findings, and what each means for Archē.**

1. **Explaining to oneself is the best-supported stand-in, and needs no one** (F2; H20, P3). A 15 to 20 minute training in explaining each line improved undergraduates' understanding of new proofs, most of it still there after 20 days. *Means:* make prompted explanation of proofs one reads core practice beside entering proofs. *Confidence:* medium, over weeks.
2. **A listener who answers back has not been shown to add to it** (F3; decision 1). Where a listener helped, a deep follow-up question did the work; an AI "student" gave adults no gain over reading. *Means:* write deep follow-up questions for each unit when it is made; test a live listener later. The evidence goes against making one core now. *Confidence:* low to medium.
3. **Written and checked work can hide what a learner does not understand, and typical tutors miss it too** (F4 to F6, F12; decision 2). Questions asked after the answer have exposed it; no rate is known. Self-report is weak. *Means:* the profile should claim only what it has seen, using stock follow-up items chosen after the learner's work. The evidence goes against H22's "faithful picture" from written work alone, and against P2 if such items are not "ordinary work". *Confidence:* medium that it happens.
4. **Where steps are known in advance, machines came close to human tutors; a checker is not such a tutor** (F1, F11; H20). Learners alone use help and free choice badly. *Means:* a hint ladder for each proof; recommendations the learner chooses among. *Confidence:* medium for problem solving, low for proof.
5. **Company's advantage for an individual's learning is small and conditional** (F9, F12, F14; H24). Offered partners were seldom met; structured tasks with a facilitator worked better. *Means:* H24's matched profiles are the weakest form of company. *Confidence:* medium over a course.
6. **Over a course, a light contact started by someone else keeps a few more learners; over years nothing is measured** (F7, F8, F14; decision 3). Self-directed adults use helpers to choose, judge their level and keep going; most mathematics doctoral students had company on offer, yet about four in ten had not finished after ten years. *Means:* no human role is shown to be needed from the start; a message the system starts is cheap and partly supported. *Confidence:* low.

**What stays unknown.** Anything over years, including persistence; anything about adults who study mathematics for its own sake; whether a listener helps with proofs; how often written proofs hide misunderstanding; whether an engine can do what helpers did.

**Ideas that had not been considered.**

- Stock follow-up items, written with each unit and chosen after the learner's work: questions that depend on the answer, with no live AI.
- A short training in explaining proofs as the first thing a learner does.
- Studying in the expectation of explaining, which is when explaining afterwards helped.
- An interview by a mathematician, on a sample of learners, as the outside check on the profile.
- A message the system starts, as the cheap part of keeping a learner going.
- Structured tasks for two learners in place of matched profiles.

## 2. Terms, labels and grades

**The question.** What does a learner who studies alone, with a written library and a machine checker, go without, compared with one who also has a teacher, a partner or a group; and what can stand in for them?

**Terms.**

- *Checker*: software that accepts or rejects a proof the learner enters. A proof assistant such as Lean checks each step against formal rules and shows what remains to be proved; it gives no hint.
- *Step-level tutor*: software that knows the expected steps of a problem, checks each step the learner takes and offers a hint at each one. It works only where the steps can be listed in advance.
- *Self-explanation*: the learner explains to themselves, aloud or in writing, why each line of a text follows; *prompted* when the material asks them to.
- *Listener who answers back*: a person or program that hears the learner's explanation and replies, for example with a follow-up question.
- *Follow-up question*: a question chosen in the light of the learner's previous answer. In the assessment literature it is called a *contingent* question.
- *Persistence*: staying with study. The sources measure it as finishing a course, passing it, returning the next year, or completing next week's quiz; none measures years of voluntary study.
- *Effect size*: the difference between two groups in standard deviations of the outcome, written d or g. About 0.2 is small, 0.5 medium and 0.8 large. A *meta-analysis* pools many studies' effect sizes.

**Labels.** Each finding ends with a label in square brackets: the kind of evidence, who was studied, the hypotheses it bears on, and the sources.

- *Kind*: controlled study (C), observation (O), expert testimony (T), our own inference (I). A meta-analysis of controlled studies counts as C.
- *Who*: school pupils, undergraduates, mathematicians, or "other:" with the population named exactly. The fixed audience is adults who study mathematics for years for its own sake. No source studied them.
- *Horizon*: one sitting; days to weeks; a course (a term or a year); years.

**Hypotheses.** H1 to H27 are numbered as in the vision statement. The nine proposals not yet ruled on are P1 to P9 in the statement's order, as in the case study: P1 no points or comparisons; P2 the profile is drawn only from ordinary work after the entrance examination; P3 AI is spent when a unit is made, so an ordinary sitting needs no live AI; P4 three content states; P5 one thing of one kind; P6 every connection has a checkable reason; P7 estimated hours kept from the daily view; P8 alternative formalised proofs in Archē's own Lean project; P9 gaps set the build order.

**How sources are labelled** (section 10): read in full; read in part; summary only (fetch tool); abstract only; search snippet only; known only from another source's account. "Read in full" means an agent downloaded the text and read all of it, or every part bearing on the claim together with the methods and results. No label was upgraded.

## 3. The list: what a teacher or partner does, and what can stand in

The first column is a job a teacher or partner does. The second says whether Archē's library and checker, as the hypotheses describe them, already do it; that column is our own inference from the wording of H3, H5, H15, H16, H18, H20, H22 and H23, since nothing has been built. The third names the stand-in with the best evidence, the fourth grades that evidence, and the fifth gives the longest time over which it was measured.

| Job a teacher or partner does | Do the library and checker already do it? (our inference) | Best-evidenced stand-in | Evidence: kind, who, strength | Longest horizon measured |
|---|---|---|---|---|
| **1. Catching an invalid step** | **Yes, for proofs entered formally**: the checker (H20). For proofs typed in prose, only with a judge (case study F7). | The checker itself. | C (reviews of tutoring systems); school pupils and undergraduates on problems with known steps. Step-level feedback near a human tutor (0.76 against 0.79). No study of a proof checker's own effect. **Medium for problems, none for proof** (F1). | A course |
| **2. Giving the next hint when stuck** | **No.** H20 names no hints; the case study left help for a stuck learner open (Q118). | Hints written for each proof's expected steps when the unit is made, ending in the step itself, offered so that they do not replace the learner's own explanation. | C, T; school pupils and undergraduates. Hints are what the tutoring review credits; in a logic-proof tutor they made finishing three times likelier (known second-hand). Many learners alone skip through hints or avoid them, and help on demand undermined self-explanation prompts. **Medium for problems, low for proof** (F1, F11). | A course |
| **3. Making the learner say the argument in their own words** | **No.** H20 asks for proofs to be entered, not explained. | Prompted self-explanation, with a 15 to 20 minute training. | C; undergraduates reading proofs, and school pupils to undergraduates in a meta-analysis (g = 0.55; d = 0.35 for proofs at 20 days). **Medium** (F2). | Days to weeks |
| **4. Asking the follow-up question** | **No.** | Deep follow-up questions written for each unit when it is made; a live listener that answers back is the untested alternative. | C, small; middle-school pupils (fixed questions beat none over three days); other: online adults (a language-model "student" no better than reading). **Low** (F3, F5). | Days |
| **5. Noticing what written work hides** | **In part.** The checker removes invalid proofs (an answer key could be matched by pattern; a checker cannot). It does not catch a learner who passes every required item but fails a neighbouring question. | Stock follow-up items chosen after the learner's work; an answer-dependent interview, by a person at cost, on a sample. | O, T; cases (one pupil), practitioners (selected Moscow pupils), undergraduates' own reports. Typical tutors do this badly too. **No stand-in tested; no rate known** (F4, F5, F6). | A course (testimony) |
| **6. Setting the difficulty and choosing what next** | **In part, on paper.** H16, H22 and H23 give it to an engine. | An engine that recommends, with the learner choosing among its recommendations. | C, O; college students and vocational students: free choice alone adds about nothing (g = 0.05) and drifts to the easy and massed; adaptive selection helped in one small study. Adaptive assessment predicts a held-out procedural item (r ≈ 0.67). The one human advantage over a machine tutor was on material above the learner's preparation. Self-directed adults got this from helpers. **Low to medium** (F1, F5, F8, F11). | One sitting to a course |
| **7. Showing another route** | **Yes, as worded.** H5 gives many proofs; H20 shows other approaches. | The library itself, with a prompt to compare the learner's proof with another. | C; school pupils in grades 7 and 8: comparing methods raised flexibility, but always with a partner and a teacher; a year-long trial relying on teachers had no effect. Guidance a learner no longer needs can hurt (F10). **Low for a learner alone** (F11). | Weeks to a school year |
| **8. Filling the gaps between problems** | **In part, untested.** H3's "where else" and P6's stated connections aim at it. | None tested. | T only: the Moscow teachers name it as a main aim of the oral defence. **No evidence for any stand-in.** | None |
| **9. Keeping the learner going** | **No.** | A proactive message the system starts; hints (which raised finishing); a designed task for two. | C (one randomised trial, quasi-experiments); other: adult distance students and online-course learners. 2 to 5 more in 100 kept over one course. **Low; nothing over years** (F7, F8). | A year |
| **10. Company: someone to talk mathematics with** | **No.** H24 defers it and leaves the talk off the platform. | A structured task for two or a small group, with a facilitator who does not give answers; not open matching (H24). | C; school pupils to undergraduates, online-course learners. Undesigned contact adds little and is seldom taken up (about 6 to 7% of offered pairs met); designed activity adds more (g ≈ 0.5). Among research mathematicians company is valued and has costs. **Medium for a course; unknown for the audience** (F9, F12, F14). | A course |

**Reading the table.** Two jobs are done, or largely done, by the library and checker as worded: catching an invalid step (the checker) and showing another route (H5, H20). Two have a solitary stand-in with good short-term evidence: saying the argument in one's own words (prompted self-explanation) and, in part, setting the difficulty (an adaptive engine; see the row). Three have no stand-in with evidence: noticing what written work hides, filling the gaps between problems, and keeping the learner going over years. The follow-up question sits between: a fixed follow-up written when the unit is made has some support; one that adapts to the learner's own argument has none yet, and would need live AI.

## 4. Findings

### F1. Where the steps are known in advance, a responsive machine came close to a human tutor over hours and weeks; for proof this is not measured, and a checker is not a step-level tutor

**Found.** In VanLehn's review, as its author's slides report it, human tutoring beat no tutoring by d = 0.79 (10 comparisons) and step-level computer tutoring by 0.76 (28). Human tutoring beat step-level tutoring by only 0.21 (10 comparisons, 3 of them reliable). Tutoring that responds only to final answers scored 0.31 (165). In a later meta-analysis, tutoring systems did not differ detectably from one-to-one human tutors (g = −0.11, 5 studies, 95% confidence interval −0.31 to 0.10); that is "no difference detected", not equality. A meta-analysis restricted to college students says in its abstract that the systems were less effective than human tutors, without a size. Bloom's "two sigma" for tutoring came from one programme run by two of his students, and the median of five meta-analyses of human tutoring is 0.40.

These systems need the expected steps of each task to be written in advance: the review's author says the task "must be solvable in advance (by experts)". The tasks were physics, algebra and physiology problems. In his experiments the human tutor did better than the machine only when students worked on material written for a more advanced course.

Archē's checker, as H20 describes it, is not such a tutor. A checker that accepts or rejects a finished proof gives answer-level feedback, the 0.31 row. A proof assistant such as Lean reports each step's validity and what remains to be proved, so it gives step-level correctness without the hints that the review credits; where it falls on that scale is our inference. No controlled study compares a proof assistant with a tutor or with no feedback. The two classroom studies of Lean found small gains for volunteers who also met weekly with a teacher and each other, so the gain cannot be credited to the checker; one names "the temptation to rely on automated tactics without fully understanding each step". In a logic-proof tutor, adding next-step hints made students about three times as likely to finish the tutor; that is persistence, not learning, and is known only through another paper's account.

*[C (review and meta-analyses of controlled studies) and T (the author's slides); school pupils and undergraduates, levels not checked for the review; one sitting to a course; H19, H20, H23; VanLehnSlides, VanLehn2011, Ma2014, SteenbergenHu2014, KulikFletcher2012, ThomaIannone2021, Bottoni2025, Stamper2013]*

**What it means for Archē.** The best-measured machine stand-in for a tutor needs two things H20 does not yet promise: hints, and steps known in advance. Hints for a proof's expected steps can be written when the unit is made, which fits P3. For a learner's own route through a proof, nobody can write them in advance. The one place the evidence locates a human advantage, material above the learner's preparation, is what H14 and H19 allow when a learner chooses freely.

**Confidence.** Medium for the problem-solving result over hours and weeks. Low that it carries to proof.

### F2. Explaining to oneself is the best-supported stand-in for the teacher who makes the learner say the argument, and it needs no listener

**Found.** Prompting learners to explain to themselves improved learning by g = 0.55 across 69 comparisons (0.61 for undergraduates, 0.44 in mathematics); against a condition where learners were given an explanation instead, the gain was 0.35 (6 comparisons). Most sessions were short and the prompts were written for each text. For proofs, a 15 to 20 minute generic training booklet, done alone and with no feedback, improved first-year undergraduates' comprehension of a new proof in a real calculus course by d = 0.41 at once and d = 0.35 twenty days later (107 students, one university). A laboratory figure of d = 0.95 compared trained with untrained explainers, so it measures training, not explaining. No independent repeat was found. A review of explaining to an absent audience finds explaining aloud works better than explaining in writing; Archē's interface is presumably written, which may weaken the effect (our inference). A meta-analysis in mathematics says in its abstract that evidence for classrooms and for retention after a delay "is much more limited".

When human tutors were told only to prompt, not to explain, eighth-graders learned no less than with ordinary tutoring (11 pupils per study, one session, a test a week later); what predicted learning was the pupils' own constructive talk. A review of discovery learning reports that eliciting explanations from learners helped (d = 0.36), while discovery with "a naive peer" did not.

*[C; undergraduates (proof comprehension, one UK university) and school pupils to undergraduates (the meta-analysis); one sitting to 20 days; H19, H20, P3; Bisra2018, Hodds2014, RittleJohnson2017, ChiEtAl2001, Evans2022 reporting Alfieri2011]*

**What it means for Archē.** The job "make the learner say it in their own words" has a solitary stand-in that costs no live AI: prompts to explain each line, and a short training in how to do it. The evidence is about reading a given proof, not about writing one. H20 speaks only of entering proofs; prompted explanation of proofs one reads is missing from it.

**Confidence.** Medium for reading proofs over days to weeks. Unknown over months.

### F3. A listener who answers back has not been shown to add to well-prompted explaining; where a listener helps, the active part is a deep follow-up question

**Found.** The one experiment that set all three side by side gave 10 undergraduates per group 30 minutes on a text about the eye. Tutoring a peer who asked questions beat explaining to a camera on recall, but explaining to oneself beat tutoring on deep understanding (effect size 1.13). It is suggestive at most: ten per group, one session, the tutors' aim was to teach rather than to understand, and one group already scored lower before the treatment. Deep questions from the peer drew a deep answer 72% of the time, shallow ones 20%. The well-known framework that ranks interactive above solitary constructive learning (ICAP) rests on a selective review; a 2023 critique found no systematic test of its order, and in the classroom study offered for it the interactive and constructive modes did not differ. A meta-analysis across studies found larger gains from teaching face to face (g = 0.84, 4 studies) than from teaching an imagined audience (0.48, 12), but its face-to-face group includes listeners who asked nothing, and its author suggests, as a question for future research, that interactivity "may have a relatively weak impact" for adults. A review reports that a listener who only listened hurt transfer compared with restudy; that study was unpublished and is given no weight here. Explaining after study done without expecting to explain added nothing in one meta-analysis (g = −0.02, abstract only) and a little in another (g = 0.23, 2 studies); we do not choose between them.

Programs as listeners: a teachable agent that asked fixed "explain more" questions beat one that asked none for middle-school pupils over three days; whether those groups were randomised is not stated. A follow-up arm with questions generated live by a language model was small, recruited later and no better than the fixed questions. In the best-controlled adult test of explaining to a language-model "student" (US adults online, one short sitting), learners did no better than plain reading, though they spent about four times as long. An agent that asked nothing let explanations stay vague. Feedback on a written explanation, rather than dialogue, improved explanation quality on transfer items in adults (d = 0.44, one sitting) but not ordinary problem solving.

*[C (small experiments and meta-analyses), T (the framework and its critics); undergraduates, school pupils, other: adults recruited online for one short session; one sitting to three days; H20, H24, P3, H25; RoscoeChi2008, ChiWylie2014, Thurn2023, Kobayashi2019F, Kobayashi2024, Lachner2022, Shahriar2024, Schmucker2024, Jin2024, ChenE2026]*

**What it means for Archē.** The evidence goes against making a live listener a required form of practice now (decision 1, H20). What it supports is cheaper: prompted self-explanation, plus deep follow-up questions written for each unit when it is made, plus feedback on the learner's written explanation where a judge exists. A listener that answers back stays a candidate to test, not a core.

**Confidence.** Low to medium. The studies are small, short and not about proof.

### F4. Written work, and even typical human tutors, can miss what a learner does not understand; a question chosen after the answer can expose it, but how often is unknown

**Found.** In recorded tutoring, tutors checked understanding by asking "do you understand?" 92% of the time and asked a real follow-up question 7% of the time; 3% of their contributions addressed misconceptions (graduate-student tutors of undergraduates; high-school tutors of 13-year-olds). Three award-winning algebra teachers tutoring pupils inferred a misconception in 2.6% of their recorded purposes. Novice tutors in live dialogue noticed 7% of the wrong ideas eighth-graders voiced and assumed the correct model 77% of the time; they did better when they only prompted the pupil to explain (13% against 0%). That study and the prompting study in F2 use the same eleven novice tutors, so they are one dataset, not two. So company does not, by itself, notice what written work hides; for skilled teachers the evidence is thin (three tutors) and the Moscow teachers below claim the opposite.

Further questioning has exposed gaps that checked work hid. A 12-year-old who passed unit tests quickly in a self-paced, answer-checked programme held systematic wrong rules that only interviews revealed. Moscow problem-sheet teachers report that a standard extra question about sequences "unexpectedly caused difficulty for a noticeable number" of pupils who had already defended every required problem on the sheet orally. Mathematics undergraduates say an oral examination showed them what written sheets did not: "when you're asked why and to explain things, you realise that you don't actually fully understand". An Open University student said: "If the tutor hadn't occasionally been there I wouldn't have been aware of how much I was missing." Writing can also under-show what a student knows: biology undergraduates randomised to an oral test scored higher than those who wrote (8.2 against 6.2 of 14, about d = 0.7 by our calculation), though that oral had no follow-up questions and the examiners were not blind.

No study gives a rate: how often a correct written proof hides a misunderstanding that a follow-up question would expose, in undergraduates or anyone. Practitioners also report the costs: an oral defence needs one teacher for three or four pupils for years, many find it more stressful, some find contingent questions unfair, and if the talk becomes an examination "only the appearance" of learning remains.

*[O (recorded tutoring, case studies, a randomised comparison of oral and written tests) and T (practitioners, students' reports); school pupils, undergraduates, other: one adult distance student, and selected Moscow school pupils; one session to a course; H20, H22, P2, P3; Graesser1995, McArthur1990, Jeong1997, Erlwanger1973, Davidovich2008, IannoneSimpson2015, Iannone2020, Brookfield1980, Huxham2012]*

**What it means for Archē.** The evidence does not support a profile that claims understanding from written work alone (decision 2; H22's "faithful picture" and P2 as worded). It does not show that written work usually fails either; the size of the problem is unknown. A machine checker removes one way of passing without understanding: an answer key can be matched by pattern, an invalid proof cannot pass. It does not remove the other: passing every required item yet failing a neighbouring question. Part of what the oral defence catches comes from stock questions ("standard additional problems") that can be written with the unit; that part needs no live AI.

**Confidence.** Medium that written and checked work can hide failures of understanding. The rate is unknown.

### F5. Machine-run follow-up questioning has evidence of validity only for choosing the next procedural item

**Found.** An adaptive algebra assessment that chooses each next item from the previous answers predicted the answer to a held-out item with a mean correlation of about 0.67 (210,102 assessments, college and school students; the authors built the system). This is contingent questioning in the narrow sense: it picks the next item, it does not question the learner's own argument. For that broader kind, a voice-AI oral examination in a business course reached high agreement among its three model graders (0.86 to 0.95), but its authors say its validity was never tested formally; a Socratic language-model assignment in an online computing course softened a drop in quiz scores but did not change unit tests; and a simulated viva has no data. None concerns proof.

Language-model tutors more broadly: a structured tutor built on solutions written in advance beat in-class peer instruction on an immediate test (physics undergraduates, one lesson, d of about 0.6 or more; the paper's counts of observations are not reconciled with its number of students); an unguarded chat assistant lowered later unaided exam scores by 17% for high-school pupils, while a guarded tutor left them unchanged; access to a general assistant raised undergraduates' scores by 0.27 standard deviations with about three quarters of the gain left after a week; and a tutor added to university courses for a semester went with lower final grades (−0.27 to −0.37) at low take-up, in a working paper.

*[O and C; undergraduates, school pupils, other: online adult workers in one study; one sitting to one semester; H20, H22, P2, P3, H25; Falmagne2007, Ipeirotis2026, Lee2025, Church2025, Kestin2025, Bastani2025, ContractorReyes2026, Liu2026, PardosBhandari2024]*

**What it means for Archē.** A follow-up question that adapts to the learner's own proof would need live AI per sitting, which P3 excludes from ordinary sittings, and its validity is untested. The successful AI tutors spent effort when the unit was made (written solutions) but still ran live; P3's "no live AI" was not what they tested.

**Confidence.** Medium on the absence of validity evidence; low on everything about proof.

### F6. Self-report is weak evidence of readiness

**Found.** High-school pupils who used an unguarded assistant did not see that they had learned less. Open University students taking a first-year mathematics module who scored low on an optional diagnostic quiz told advisers they "felt confident"; taking the quiz predicted passing (about 60% against 40%) better than the score did, in observational data. The scouting report found readers' judgements of their own understanding of texts weakly related to their test scores (a pooled correlation of 0.18, where 1 is perfect and 0 none; known here only from the scouting report's account).

*[O and C; school pupils, other: Open University part-time students on a service mathematics module; one course; H22, P2; Bastani2025, Calvert2016, scouting report section 1]*

**What it means for Archē.** H22 starts the profile from what the learner reports. That start should be marked as weak and replaced as work comes in. A teacher's quick "let me see you do one" is the stand-in, and it is a follow-up item.

**Confidence.** Medium.

### F7. Over a course, a light human contact that someone else starts keeps a few more distance learners; over years nothing is measured

**Found.** Distance courses keep slightly fewer students than classrooms (g = −0.06; −0.09 for courses where students do not meet at the same time), and no coded feature of the courses, contact included, predicted retention; achievement in mathematics, science and engineering also favoured the classroom slightly (g = −0.10). At the UK Open University, a single friendly phone call before the course raised end-of-course retention by about 4 to 5 percentage points against controls balanced on predicted success; the paper does not say how students were assigned, and its author grants that "any contact of a reasonable friendly nature" might do the same. Randomised one-way motivational emails over a year to 3,374 distance law students raised retention by about 2.3 points, at a significance of about 10%; those emails were sent in bulk, so "started by someone else" need not mean a person. A light prompt to recruit one's own progress checkers did not raise completion detectably in a massive online course (+0.89 points, 95% interval −0.22 to +1.99). In university science and mathematics courses, small-group learning beat ordinary teaching on persistence by d = 0.46 (10 samples), but persistence there mostly means passing the course with a C or better, and the comparison is with lectures, not with solitary study.

Over years: only description. About 14% of an Open University entry cohort graduated (second-hand); 15.7% of distance law students against 61.5% face to face, with self-selection; of the first cohort of HarvardX and MITx learners, 37.5% registered again the next year and 7.8% five years later. Commitment (paying, stating an intention to finish) tracks completion far more strongly than any intervention found.

*[C (one randomised trial, quasi-experiments, meta-analyses) and O; other: adult distance and open-university students, adult learners in massive online courses, and undergraduates; a course to a year for interventions, years for description only; H19, H24, H25, P1; Bernard2004, Simpson2008, Inkelaar2015, Kizilcec2020, Springer1999, Reich2019]*

**What it means for Archē.** If a human role is built in from the start (decision 3), the evidence points to a light contact initiated by someone else, early, not to tutoring; and the emails suggest part of that effect needs no person, though prompts at scale faded within weeks. Nothing shows any human role keeps a learner going for years. The fixed audience is self-selected for commitment, so these averages may not describe it.

**Confidence.** Low to medium for one course; none for years.

### F8. Self-directed adults are seldom truly alone, but they keep control, and helpers advise rather than teach

**Found.** In interviews from the 1960s, 40 adults who planned their own learning projects got help from 424 people, at least 4 each and 10 on average; "we have not yet found an actual example" of learning with no helper. Helpers advised on what to learn next, which resources to use, motivation and "estimating his level of learning"; they did not control the project. Learners who expect "to get along with just printed materials" may meet "considerable difficulty and frustration". Yet the same learners chose to plan alone because the self is "always available ... without cost" and others' fixed sequences frustrate them. Among 25 English adults recognised for expertise gained without instruction (gardening, chess, bee-keeping and the like; none in mathematics), the successful built "learning networks of fellow enthusiasts"; they were partly selected for recognition by such enthusiasts, so this is weak.

*[O (retrospective interviews); other: self-directed adults in Ontario in the 1960s, and recognised hobby experts in England; years, recalled; H19, H22, H23, H24; Tough1971, Brookfield1980]*

**What it means for Archē.** The nearest population to the fixed audience used people for four jobs: choosing what next, judging their own level, motivation, and finding resources. H16, H22 and H23 give the first two to the engine. Whether an engine does them as well as an adviser is untested. The assumption of a learner with no one at all is not what the nearest population does.

**Confidence.** Low. Old, retrospective and not about mathematics.

### F9. Company's measured advantage for an individual's learning is small and conditional, and undesigned contact adds little

**Found.** Learning in small groups beat learning alone with the same computer task by d = 0.15 on individual tests (178 comparisons from 100 studies; populations from school to college and training, split not counted; short sessions); about zero when groups were only encouraged to work together (−0.04), with exploratory tools (+0.04) and for learners of middle ability (+0.09). No category favoured working alone significantly. Designed student-to-student activity raised achievement (g = 0.50 to 0.52) and mere opportunity to interact much less (0.11 to 0.22, the classroom figure not significant). Offered a discussion partner in a massive online course, 54 of 946 invited students met, and the offer had no effect on completing quizzes (−0.0001). Worked examples were learned better alone and unguided problem solving better together (school pupils; abstracts only); groups were less efficient than individuals on easy tasks, with the same scores (one sitting, 15-year-olds).

Against solitude: social loafing (d = 0.44) vanishes for valued tasks (−0.10) and complex ones; recalling together lowers what the group recalls at the time (d = −0.56) but raises later individual memory (d = +0.59); a transfer meta-analysis favours groups (abstract only).

*[C (meta-analyses and experiments); school pupils, undergraduates, other: trainees, adult learners in a massive online course, and college students in laboratory memory and effort tasks; one sitting to a course; H19, H24, P1; Lou2001, Borokhovski2016, Borokhovski2012, Zhang2017, Retnowati2017, Retnowati2018, Kirschner2011, Karau1993, Marion2016, Pai2015]*

**What it means for Archē.** H24 as worded (matching profiles, talk away from the platform) is undesigned contact: the evidence expects little from it for learning, and most offers will not be taken up. If company is wanted, a designed task between two learners is what the evidence supports. The classic costs of groups are small under the audience's conditions (valued, hard work), so they are not a strong argument for solitude either.

**Confidence.** Medium over sittings and courses. Unknown for the fixed audience.

### F10. Experts' practice alone predicts skill as well as teacher-designed practice, but nobody measured learning with no teacher at all

**Found.** Among 377 adult tournament chess players, serious study and related activity predicted peak rating far more (β = 0.62) than lessons (0.19), and lessons did not make study more effective; private lessons stayed an independent predictor (recollections, association only, and the paper does not say "serious study" was solitary). Among 39 violin students, practice alone and teacher-designed practice explained similar shares of skill (26% and 23%); the best practised alone less than the good. The original theory gives the design of practice, the diagnosis of errors and the order of tasks to a teacher, and cites older work finding no gain beyond about four hours a day of such practice (a lead, not a finding). Guidance that helps beginners hurts more knowledgeable learners (differences of 0.45 to 2.99 standard deviations across studies of instructional materials).

*[O and C; other: adult tournament chess players, conservatory violin students; years, recalled; and a review of controlled studies of mixed populations; H19, H20, H22, H23; Burgoyne2019, Macnamara2019, Ericsson1993, Kalyuga2007]*

**What it means for Archē.** Solitary work as the bulk of the hours (H19) is consistent with how experts train. The teacher's jobs that remain (diagnosis and ordering) are the ones H22 and H23 hand to the engine, and none of these sources tests software in that role. For an advanced learner, other routes and explanations should come on request or when the profile says they are new (H20), not by default (our inference from the review).

**Confidence.** Low for transfer to mathematics.

### F11. Setting the difficulty, being stuck and seeing another route: a machine can carry most of each, but learners alone use choice and help badly, and comparison was tested only with company

**Setting the difficulty.** Learners who choose alone choose in predictable, partly harmful ways. College students allowed to drop flashcards they thought they knew recalled less (59% against 63%); 78% did better with spaced study but only 22% thought spacing had helped them (one laboratory programme, minutes per session). Giving learners control of what they study adds about nothing on average (g = 0.05, 18 studies, abstract only; a second meta-analysis of adult training says "no different", abstract only). Choosing tasks by an adaptive rule helped: vocational students whose tasks were fitted to their competence scored higher a week later (about d = 0.7 by the sweep agent's calculation), though they also trained about 40 minutes longer. Letting the learner choose among tasks the program had preselected raised involvement but not scores.

**Being stuck.** In tutoring systems for school geometry, many learners use help badly: 68% of intermediate hint levels were viewed for under a second, and after three errors on a step only 34% of next actions were hint requests. Teaching help-seeking changed behaviour over months but not learning, in two studies. Help on demand undermined self-explanation prompts when both were offered (known through a review). Being stuck is not only a cost: struggling on a problem before being taught gave g = 0.36 on conceptual knowledge and transfer (53 studies, hours to a few days, mostly school pupils; 0.28 for undergraduates), and none on procedures. Its effects were larger when instruction built on the learners' own attempts and with group work, both usually supplied by a teacher or peers; in short interventions, individual work did better. No source says how long to leave a learner stuck.

**Another route.** Comparing two solution methods side by side raised pupils' flexibility, and their conceptual knowledge when they already knew one method (grades 7 and 8, two-week retention). Every positive study had pupils in pairs and an adult closing the lesson, so comparison by a learner alone is untested. In a year-long trial that relied on teachers to bring the materials in (76 teachers, 1,367 pupils), use was low and there was no overall effect.

*[C (experiments and meta-analyses) and O; school pupils, other: college students in laboratory sessions, vocational students; minutes to one school year; H14, H16, H18, H19, H20, H23, P3; KornellBjork2007, Karich2014, Carolan2014, Corbalan2008, Aleven2016, RollHelpTutor2010, SinhaKapur2021, RJStar2009, RJStarDurkin2017]*

**What it means for Archē.** Setting the difficulty needs no person: an engine that recommends, with the learner free to choose among its recommendations, is what the evidence supports (H16, H19, H23). Free choice alone is not. Help for a stuck learner should be a ladder written for each proof, with the last rung showing the step, and it should not sit beside the self-explanation prompts in a way that lets it replace them (P3). Showing another route (H5, H20) is the job the library does as worded, but the evidence that comparison helps comes from pupils with a partner and a teacher; a prompt to compare the learner's own proof with another is our proposal, untested alone.

**Confidence.** Medium on learners' biased choices and help use, over sittings to months. Low on proof.

### F12.Peers can judge written work roughly, but much of the signal is presentation; offers to meet are seldom taken up; what worked was structured and facilitated

**Found.** First-year mathematics undergraduates comparing pairs of each other's written explanations of a calculus concept ranked them in fair agreement with experts (r = 0.77; 193 students, one week). But people who had never studied calculus reached r = 0.64, and script length alone correlated 0.45 with the experts' ranking. Expert rankings of 40-word summaries of a proof were reliable (median r = 0.73) but agreed only weakly with a proof-comprehension test (r = 0.28; 143 real-analysis students). In a computer-science course with proofs, peer graders often gave full marks to wrong solutions because "many reviewers miss the error". Peer assessment helps the assessor's own learning a little (g = 0.31), not detectably more than self-assessment (g = 0.23) (abstract only). In massive online courses peers graded close to staff on average (r = 0.73) but marked their own work 7% higher.

Offers of company: about 7% of online learners invited to a one-to-one discussion held one, and the invitation had no measurable effect; randomised study trios in an online chemistry course raised belonging but not, on average, grades (296 undergraduates, 10 weeks). What worked was structured: the Emerging Scholars workshops (12 to 20 students on hard problems two or three times a week, with a facilitator who does not answer questions) are coded in a meta-analysis at large effects on achievement and about 0.4 on persistence, from self-selected, mostly quasi-experimental studies of undergraduates. Among research mathematicians, MathOverflow answered 90% of 100 sampled questions, but it assumes a shared research background; the Polymath participants describe learning from each other and also public mistakes, heavy time demands and intimidation of outsiders. No study of Mathematics Stack Exchange or similar sites as places of learning was found.

*[C and O; undergraduates, mathematicians (MathOverflow, Polymath), other: online-course learners; one week to a term; H20, H22, H24, P1, P2; JonesAlcock2014, Davies2020, Sajjadi2016, Double2020, Kulkarni2013, Zhang2017, Zhou2023, HsuMurphyTreisman2008, Springer1999, MartinPease2013, PolymathRetro2014]*

**What it means for Archē.** Peers are weaker than the checker at catching errors in proofs, and peers' judgements of written work partly reward presentation, which is further evidence against judging understanding from written work alone (decision 2). Peer comparison sits uneasily with P1. If company is offered, the supported form is a structured, facilitated task, not open matching (H24).

**Confidence.** Medium for undergraduates over a week to a term. Unknown for the audience.

### F13. Nothing studied the fixed audience

No source in this report studied adults who study proof-based mathematics for years for their own sake, alone or with others. Searches for adults learning mathematics on their own found none. The nearest populations are self-directed adults in other domains, distance and open-university students, online-course learners, adult chess players, and mathematics undergraduates reading short proofs. Every inference to the audience is ours.

*[I, from failed searches; all strands]*

### F14.Among mathematicians, company is on offer and valued, yet many leave; nothing links contact to persistence over years

**Found.** In the Council of Graduate Schools baseline, 57% of doctoral entrants in mathematics and the physical sciences (combined; 3,043 entrants, 1992 to 1995) had completed within ten years; the rest includes some still enrolled. Doctoral programmes offer advisers, seminars and cohorts, so company on offer is not sufficient for persistence (our inference); against this, studies of mathematics doctoral students argue that many who leave never had that company in practice (abstracts only). In a survey of 1,117 science and engineering doctoral students, loneliness went with intent to quit (β = 0.45), but the 83 mathematics students reported the least loneliness on three of four scales; the outcome is intention, not leaving. Of 70 research mathematicians interviewed in 1997, only 4 worked only alone; they valued collaboration ("you feel much less isolated") and named its costs (aggressive seminars, competition, doubt that people with almost identical knowledge gain from each other). Mathematicians reading proofs alone test them against examples and break them into parts (9 and 10 mathematicians, one sitting each).

The only controlled comparison of a year or more found was in another domain: older adults kept up exercise better at home, with remote contact by telephone, than in a scheduled group class, at one and two years (357 and 269 adults; abstracts only).

*[O and T, plus one cross-domain controlled trial; mathematicians, other: mathematics and physical-science doctoral students, science and engineering doctoral students, older adults exercising; years; H20, H22, H24, P1; CGS2008, Stoa2022, Herzig2004, Golde2005, Burton1999, WeberMejia2011, WilkersonJerde2011, King1991, King1995]*

**What it means for Archē.** For decision 3, the nearest long evidence points neither way: company on offer did not keep most doctoral students, and the one long trial favoured practice alone with light remote contact over a scheduled group. Matching learners with "almost identical knowledge" (H24's matching profiles) is the case the mathematicians doubted. Mathematicians' own solitary strategies (test against an example, break into parts) are prompts a library can give.

**Confidence.** Low.

## 5. The three decisions

### 5.1 Is explaining a proof to a listener who answers back a core form of practice, beside entering a proof for checking? (H20)

**What the evidence says.** Explaining is core; a listener who answers back is not shown to be. Prompted self-explanation has the best evidence of any stand-in in this report, including for proofs (F2). The one direct three-way test found explaining to oneself better on depth than explaining to a questioning peer (F3). Where a listener helped, what helped was a deep follow-up question, and fixed questions written in advance did as well as live ones in the one small comparison (F3). The best adult test of explaining to a language-model "student" found no gain over reading (F3).

**What it suggests (our inference).** Add to H20 a second core form of practice that needs no listener: explaining each line of a proof one reads, with a short training at the start and prompts in the material. Write deep follow-up questions for each proof when it is made (P3). Treat a live listener that answers back as an experiment for a later, paid sitting (H25), to be tested against prompted self-explanation on the same proofs. **The evidence goes against** making a live listener required, as far as it goes; it is too thin to rule one out.

### 5.2 May the profile claim understanding from written work alone, or does it need follow-up questions that depend on the learner's answer? (H22, P2)

**What the evidence says.** Written and checked work can pass while understanding is missing, and can also under-show it (F4). Typical human tutors do not catch this either (F4). Questioning after the answer has exposed it in cases and testimony, but no rate is known (F4). The narrow machine form of contingent questioning, choosing the next item from the previous answers, has validity evidence for procedures; the broad form, questioning the learner's own argument, has none (F5). Self-report is weak (F6).

**What it suggests (our inference).** The profile should not claim "understands" from finished written work alone. It can claim narrower things it has seen: produced a valid proof of this statement; explained this proof's steps; answered these follow-up items. Each unit can carry stock follow-up items written when it is made (neighbouring claims, "what if this hypothesis is dropped", the role of a named step), chosen after the learner's work and therefore contingent in the narrow sense, at no live cost. Whether such items count as "ordinary work" under P2 is a ruling for the owner (Q78). **The evidence goes against** H22's "faithful picture" drawn from written work alone, and against P2 if "ordinary work" excludes follow-up items. It does not show that written work usually fails.

### 5.3 Must any human role be built in from the start, not deferred? (H24)

**What the evidence says.** For learning within a sitting or a course, no source shows that a human partner must be present: the machine stand-ins came close where steps are known (F1), explaining alone works (F2), and company's average advantage is small and conditional (F9). For staying with study, a light contact started by someone else adds a few points over one course (F7). Self-directed adults use helpers to choose, to judge their level and to keep going (F8). Over years, nothing is measured either way (F7, F13).

**What it suggests (our inference).** No human role is shown to be needed from the first release for learning. Two cheap things have some evidence and could be built early without a person: a proactive message that the system starts, and designed exercises a pair could do. H24 as worded, profile matching with talk away from the platform, is the form of company the evidence expects least from (F9). Whether the fixed audience leaves without people over years can only be learned by watching a cohort (section 8). **The evidence neither supports nor goes against** H24's deferral; it goes against expecting much from H24's undesigned form.

## 6. What is known over hours and weeks, and what over years

| Horizon | What is known | Main sources |
|---|---|---|
| One sitting | Step-level tutors near human tutors on problems with known steps. Prompted self-explanation helps reading. Explaining to oneself beat explaining to a questioning peer on depth (one study). Groups slightly better than individuals on later individual tests, about zero without structure. Explaining to a language-model "student" no better than reading. | VanLehnSlides, Bisra2018, RoscoeChi2008, Lou2001, Schmucker2024 |
| Days to weeks | Self-explanation training for proofs kept most of its effect at 20 days. A teachable agent raised effort over two or three lessons, not learning. Encouraging discussion raised next-week quiz completion a little; prompts faded within one to two weeks. A general AI assistant's gain was three-quarters intact after a week. | Hodds2014, Chase2009, Zhang2017, Kizilcec2020, ContractorReyes2026 |
| A course (a term or a year) | Small groups beat lectures on passing the course (d = 0.46). A phone call before the course or emails during a year kept 2 to 5 more students in 100. Distance courses keep slightly fewer students. Tutoring systems' gains are smaller in studies of 17 weeks or more, but test type, not length, explains most of that. A course-integrated AI tutor went with lower grades. | Springer1999, Simpson2008, Inkelaar2015, Bernard2004, KulikFletcher2012, Liu2026 |
| Years | Only description: about one in seven distance students graduates; of one online-course cohort, 7.8% were still registering five years on; self-directed adults recall many helpers; chess players' study over decades predicts rating more than lessons do. No intervention, with or without people, has been tested over years. | Inkelaar2015, Reich2019, Tough1971, Burgoyne2019 |

**Persistence, plainly.** Persistence is measured only as finishing or passing a course, returning in a year, or doing next week's quiz. Every intervention evidence stops at one course or one year. Whether a learner with no teacher or partner keeps studying for years is unknown.

## 7. The case study's questions

R is not in the case study's index by field (its section 5.14), so the questions below were chosen here by the ticket's test: whether the answer turns on practice with or without other people. All fourteen blocking questions are listed first, with a verdict on each; then the other questions that bear. "Answers in part" means the evidence narrows the options without settling the question.

**Blocking questions.**

| Q | Short form | Verdict | Evidence and what it says |
|---|---|---|---|
| Q01 | Formulation or statement as the unit | does not bear | |
| Q18 | Which moves get a technique unit | does not bear | |
| Q32 | Evidence that a learner sees a connection, not just translates | answers in part | Producing work is a weak sign of understanding, and a question chosen after the answer can expose what the work hides (F4). Evidence of a connection needs an item the learner was not handed, asked after their work, such as a stock follow-up item (5.2). |
| Q37 | What H15's clauses require | does not bear | |
| Q38 | What "locked" does | does not bear | |
| Q44 | Which proof a learner meets first | does not bear directly | The one human advantage over a machine tutor was on material above the learner's preparation (F1), which bears on reach, not on which proof. |
| Q77 | What H22's "stated confidence" is | answers in part | Self-report is weak (F6); written work errs both ways (F4); so a confidence drawn from written work alone should be stated as a claim about the items seen, not about understanding (5.2). |
| Q78 | Are diagnostic probes "ordinary work" under P2? | answers in part | The teacher's follow-up question is the stand-in with most support for noticing what work hides (F4), and stock follow-up items can be written with the unit (F4, F5). Whether they are "ordinary work" is the owner's ruling; the evidence says a profile without them claims too much. |
| Q93 | Who judges a written proof, and is entering one part of an ordinary sitting? | answers in part | Typical human tutors diagnose poorly (F4); machine follow-up of a learner's own argument has no validity evidence (F5); a checker removes invalid proofs but not hidden gaps (F1, F4). The question of the judge belongs to the report on judging proofs. |
| Q94 | What the system does when it cannot trust its judgement | does not bear directly | A human judge at cost is one option; no evidence here on when to call one. |
| Q95 | Recognising techniques in a typed proof | does not bear | |
| Q99 | Does the sentence say what the formal statement says? | does not bear | |
| Q100 | What "reviewed by a human" covers | does not bear | |
| Q108 | The outside criterion for the profile | answers in part | An answer-dependent interview by a mathematician on a sample of learners is the criterion the evidence offers (F4); held-out items are the narrower one used for adaptive assessment (F5). See section 8, item 2. |

**Other questions that bear.**

| Q | Short form | Verdict | Evidence and what it says |
|---|---|---|---|
| Q29 | When to push against what a learner leans on | answers in part | Guidance a learner no longer needs hurts (F10); other routes on request or when new to the learner. |
| Q51 | What to say when a learner chooses against the recommendation | answers in part | Adult self-directed learners value control and resent imposed sequences (F8); experts' tutors set the difficulty (F10). One line of reason, not insistence, fits both (our inference). |
| Q73 | Telling a hard exercise from an impossible one | answers in part | Being stuck before instruction helped conceptual learning (F11), so a hard item is not only a cost; a machine-detectable signal of being stuck too long exists for step-based practice only. Nothing tells hard from impossible for a proof. |
| Q80 | Does the profile ever say "understands"? | answers in part | Not from written work alone (5.2). |
| Q81 | What a learner sees of the profile | answers in part | Practitioners give no marks to keep the talk from becoming an examination (F4); a rating "may demotivate the weaker half" (Kovaldji2015). Bears on P1. |
| Q86 | Is practice the same stream as measurement? | answers in part | When the follow-up is an examination, learners prepare differently and some feel it unfair (F4). |
| Q88 | Does a valid proof by another route say anything about a technique not chosen? | does not bear | |
| Q90 | May a self-assessed item move an entry beyond "reported"? | answers | No: self-report is weak evidence (F6). |
| Q91 | Are time and hints evidence? | answers in part | Hints raised persistence in a logic tutor (F1). Raw hint use goes with lower learning through who asks, so hints are evidence only through a model, not as a count (F11). |
| Q109 | Enough learners for pooled estimates | does not bear directly | Uptake of offered company is low (F9), so anything that needs pairs of learners will need many learners. |
| Q116 | Who sets the standard of rigour for a learner's proof | answers in part | In the Moscow sheets the teacher sends proofs back for rework and teaches the pupil "to speak and to write" (F4); a checker can hold a fixed standard, but no evidence says which standard helps learning. |
| Q117 | Default work on a proof first met | answers in part | Prompted self-explanation, with a short training, has the best evidence for reading proofs (F2). |
| Q118 | Help for a learner stuck alone without live AI | answers in part | Hints written for expected steps are the measured stand-in for a tutor (F1); learners alone use help badly, a last hint that shows the step is needed to get unstuck, and help on demand can displace self-explanation (F11). |
| Q119 | Recording a specific false belief | answers in part | Even tutors rarely diagnose specific misconceptions (F4); a wrong option designed to point to one belief is a stand-in that needs no person. |
| Q126 | Recourse when a check rejects a correct answer | does not bear directly | |
| Q130 | What to hide from a learner who means to find a result | answers in part | Discovery without guidance is worse for beginners, and a naive peer does not help (F2, F9); problems set after an explanation can help (Evans2022). Bears on H18. |
| Q138 | Kinds of sitting | answers in part | A paid sitting with a listener or judge, beside ordinary sittings, is the form the evidence leaves open (5.1). |
| Q147 | What the learner is shown after an answer | does not bear directly | The evidence here is on hints and on feedback on explanations (F3, F11), not on what to show after an answer. |
| Q148 | Keeping a learner's own writing | answers in part | Feedback on the learner's written explanation helped in two studies (F3); that needs the writing kept. |
| Q159 | Commentary written for a proof, or generic prompts | answers in part | Generic training to explain each line helped and lasted 20 days (F2); the case study's own reading found line-by-line commentary no better and retained worse. |

## 8. What only a prototype can settle

1. **Explaining with and without a listener, on proofs.** Learners from the audience read the same proofs under prompted self-explanation alone, with fixed follow-up questions written in advance, and with a live listener that answers back; measured on follow-up items given later, not on how the session felt. This settles decision 1 for this audience.
2. **What written work hides here, and how often.** For a sample of learners and units, compare what the profile says with an answer-dependent interview by a mathematician who does not see the profile. That gives the rate F4 could not find and doubles as the outside criterion the case study asks for (Q108).
3. **Stock follow-up items.** Whether follow-up items written when a unit is made catch most of what an interviewer catches, and at what cost per unit.
4. **Keeping going.** A cohort followed for a year or more, with and without a proactive message started by the system, and with and without a designed pair activity. Only this can say anything about persistence for this audience.
5. **Being stuck.** Whether hints written for a proof's expected steps help or short-circuit a learner who means to find the proof (H18), and how learners use them.
6. **Uptake.** Whether learners in this audience take up a pairing at all; online-course learners mostly did not.

## 9. What was left out, and follow-ups

**Not covered.** Books were not read. Non-English sources were limited to two Russian texts on the Moscow problem sheets. The literature on peer tutoring in schools, on mentoring, on communities of practice and on havruta paired study was not searched beyond the scouting report. The motivational work of expert tutors (Lepper) was not read. Mathematicians' own accounts of learning alone or with others are left to C. Four strands the completeness critic named were not searched: how well learners notice their own gaps (the illusion of explanatory depth, calibration of judgements of understanding), which is the solitary stand-in for noticing; undergraduates' validation of proofs; feedback by language models on mathematical proofs; and price or other commitment devices (H25). Studies of Mathematics Stack Exchange and similar sites as places of learning were searched for and none was found.

**Sources that matter and could not be read**, for the owner to fetch: Bernard2009 (the ticket's starting point; abstract only), VanLehn2011 (known through its author's slides), Alcock2020 (whether solitary or collaborative study predicts attainment in undergraduate mathematics; result unknown), Simpson2004 (the design of the phone-call trials), Iannone and Simpson 2012 (outcomes of oral assessment in mathematics), Nokes-Malach and others 2015 (when collaboration helps), Lepper and Woolverton 2002 (what expert tutors do for motivation), Mejía-Ramos and others 2012 (assessing proof comprehension).

**Follow-ups proposed for later rounds.**

- From A: the self-explanation and retrieval evidence beyond a sitting; whether explaining with a teaching expectancy holds over weeks.
- From B: studies of undergraduates explaining or defending proofs, and of pairs against individuals on proof tasks (none found here).
- From C: mathematicians' accounts of learning alone, and of what a supervisor or colleague supplied.
- From G: the rate at which written proofs hide misunderstanding, and the validity of follow-up items; the outside criterion for the profile.
- From H: language-model listeners and judges on proofs, over weeks.
- From I: persistence over years without rewards, and whether a proactive message counts as a reward under P1.
- From J: coaching in crafts where most practice is solitary (chess, music), and what the coach does that a book cannot.

## 10. Sources

Sources are grouped by strand. "Relied on; full text not read" flags a source that carries a claim although nobody read beyond an abstract, snippet or another source's account; the owner may wish to fetch those.

### 10.1 Tutoring and step-level feedback

| Key | Source | How read | Flag |
|---|---|---|---|
| VanLehn2011 | VanLehn, K. (2011). The relative effectiveness of human tutoring, intelligent tutoring systems, and other tutoring systems. *Educational Psychologist* 46(4), 197–221. doi:10.1080/00461520.2011.611369 | known only from another source's account (the author's slides; Ma2014; KulikFletcher2012) | **relied on; full text not read; the owner may wish to fetch it.** Closed at the publisher; the author's pages need a sign-in. |
| VanLehnSlides | VanLehn, K. (2011, 2012). Keynote slides, ICCE 2011 (<https://www.nectec.or.th/icce2011/speakers/ICCE2011_kurt_20111117.pdf>) and MIT symposium slides (<https://quality.mit.edu/files/2012/01/Quality-Symposium-Kurt-VanLehn.pdf>). The author's own summary of VanLehn2011 and of his experiments. | read in full (expert testimony about controlled studies) | |
| KulikFletcher2012 | Kulik, J. A., & Fletcher, J. D. (2012). *Effectiveness of Intelligent Tutoring Systems*. IDA Document D-4664. <https://www.ida.org/-/media/feature/publications/e/ef/effectiveness-of-intelligent-tutoring-systems/d-4664.ashx>. The 2016 journal version (*RER* 86(1)) was not read; its figures differ. | read in part | |
| Ma2014 | Ma, W., Adesope, O. O., Nesbit, J. C., & Liu, Q. (2014). Intelligent tutoring systems and learning outcomes: a meta-analysis. *Journal of Educational Psychology* 106(4), 901–918. <https://www.cs.uky.edu/~sgware/reading/papers/ma2014intelligent.pdf> | read in part | |
| SteenbergenHu2014 | Steenbergen-Hu, S., & Cooper, H. (2014). A meta-analysis of the effectiveness of intelligent tutoring systems on college students' academic learning. *Journal of Educational Psychology* 106(2), 331–347. | abstract only | relied on; full text not read |
| ChiEtAl2001 | Chi, M. T. H., Siler, S. A., Jeong, H., Yamauchi, T., & Hausmann, R. G. (2001). Learning from human tutoring. *Cognitive Science* 25, 471–533. <https://education.asu.edu/sites/default/files/lcl/image3_2.pdf> | read in part | |
| Graesser1995 | Graesser, A. C., Person, N. K., & Magliano, J. P. (1995). Collaborative dialogue patterns in naturalistic one-to-one tutoring. *Applied Cognitive Psychology* 9, 495–522. <https://talkbank.org/class/access/0docs/graesser1995.pdf> | read in part | |
| McArthur1990 | McArthur, D., Stasz, C., & Zmuidzinas, M. (1990). *Tutoring Techniques in Algebra*. RAND Note N-3231-NSF; ERIC ED384521. <https://files.eric.ed.gov/fulltext/ED384521.pdf> | read in part | |
| ChiSilerJeong2004 | Chi, M. T. H., Siler, S. A., & Jeong, H. (2004). Can tutors monitor students' understanding accurately? *Cognition and Instruction* 22(3), 363–387. | search snippet only | not relied on for any number (Jeong1997 used instead); the owner may wish to fetch it |
| LepperWoolverton2002 | Lepper, M. R., & Woolverton, M. (2002). The wisdom of practice: lessons learned from the study of highly effective tutors. In J. Aronson (ed.), *Improving Academic Achievement*, 135–158. | search snippet only | not relied on; the motivational work of expert tutors is the main unread source on "keeping the learner going" |
| Bloom1984 | Bloom, B. S. (1984). The 2 sigma problem. *Educational Researcher* 13(6), 4–16. | known only from another source's account (KulikFletcher2012, Ma2014, ChiEtAl2001) | |
| Kestin2025 | Kestin, G., Miller, K., Klales, A., Milbourne, T., & Ponti, G. (2025). AI tutoring outperforms in-class active learning. *Scientific Reports* 15, 17458. <https://www.nature.com/articles/s41598-025-97652-6.pdf> | read in full (supplement not read) | |
| Bastani2025 | Bastani, H., Bastani, O., Sungu, A., Ge, H., Kabakcı, Ö., & Mariman, R. (2025). Generative AI without guardrails can harm learning: evidence from high school mathematics. *PNAS* 122(26), e2422633122. Europe PMC full text PMC12232635. | read in full (supplement not read) | |
| PardosBhandari2024 | Pardos, Z. A., & Bhandari, S. (2024). ChatGPT-generated help produces learning gains equivalent to human tutor-authored help on mathematics skills. *PLOS ONE* 19(5), e0304013. | read in part | |
| FischerRauRilke2025 | Fischer, M., Rau, H. A., & Rilke, R. M. (2025). AI tutoring enhances student learning without crowding out reading effort. IZA DP 18338. <https://docs.iza.org/dp18338.pdf> | read in part | |
| ContractorReyes2026 | Contractor, Z., & Reyes, G. (2026). Experimental evidence on the learning impact of generative AI. IZA DP 18792. <https://docs.iza.org/dp18792.pdf> | read in part | working paper |
| Liu2026 | Liu, J., and others (2026). The effects of course-integrated AI tutoring on student performance and engagement: a randomized university trial. IZA DP 18989. <https://docs.iza.org/dp18989.pdf> | read in part | working paper |
| Amanlou2026 | Amanlou, M., and others (2026). Beyond access: guided LLM scaffolding for independent learning in undergraduate statistics. ICCE 2026; arXiv:2606.01375. | read in part | |
| ThomaIannone2021 | Thoma, A., & Iannone, P. (2021). Learning about proof with the theorem prover LEAN: the abundant numbers task. *International Journal of Research in Undergraduate Mathematics Education*. <https://ueaeprints.uea.ac.uk/id/eprint/81058/1/Published_Version.pdf> | read in part | |
| Bottoni2025 | Bottoni, M. L., Cattaneo, A. S., & Saçıkara, E. (2025). Teaching "Foundations of Mathematics" with the Lean theorem prover. arXiv:2501.03352. | read in part | |
| Stamper2013 | Stamper, J., Eagle, M., Barnes, T., & Croy, M. (2013). Experimental evaluation of automatic hint generation for a logic tutor. *IJAIED* 22(1–2), 3–17. | known only from another source's account (Cody2021) and a snippet | relied on (one sentence); full text not read |
| Cody2021 | Cody, C., Maniktala, M., Lytle, N., Chi, M., & Barnes, T. (2021). The impact of looking further ahead: a comparison of two data-driven unsolicited hint types in a logic tutor. arXiv:2102.05741; <https://par.nsf.gov//servlets/purl/10431741> | read in part (only its account of Stamper2013 used) | |

### 10.2 Explaining

| Key | Source | How read | Flag |
|---|---|---|---|
| Hodds2014 | Hodds, M., Alcock, L., & Inglis, M. (2014). Self-explanation training improves proof comprehension. *Journal for Research in Mathematics Education* 45(1). Author's manuscript: <https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf> | read in full (appendix materials not read) | |
| Bisra2018 | Bisra, K., Liu, Q., Nesbit, J. C., Salimi, F., & Winne, P. H. (2018). Inducing self-explanation: a meta-analysis. *Educational Psychology Review* 30, 703–725. Third-party copy of the published article. | read in part | |
| RittleJohnson2017 | Rittle-Johnson, B., Loehr, A. M., & Durkin, K. (2017). Promoting self-explanation to improve mathematics learning: a meta-analysis and instructional design principles. *ZDM* 49, 599–611. | abstract only | relied on (its abstract's caution on classrooms and delay); full text not read |
| ChiWylie2014 | Chi, M. T. H., & Wylie, R. (2014). The ICAP framework. *Educational Psychologist* 49(4), 219–243. <https://csi.asu.edu/wp-content/uploads/2018/01/ChiWylie2014ICAP.pdf> | read in part | |
| Thurn2023 | Thurn, C. M., Edelsbrunner, P. A., Berkowitz, M., Deiglmayr, A., & Schalk, L. (2023). Questioning central assumptions of the ICAP framework. *npj Science of Learning* 8, 49. | read in full | |
| Kobayashi2019F | Kobayashi, K. (2019). Interactivity: a potential determinant of learning by preparing to teach and teaching. *Frontiers in Psychology* 9, 2755. | read in full | |
| Kobayashi2019J | Kobayashi, K. (2019). Learning by preparing-to-teach and teaching: a meta-analysis. *Japanese Psychological Research* 61, 192–203. | search snippet only (and its author's reanalysis in Kobayashi2019F) | not relied on directly; open access but blocked by a bot challenge on 30 November 2026 |
| Kobayashi2024 | Kobayashi, K. (2024). Interactive learning effects of preparing to teach and teaching: a meta-analytic approach. *Educational Psychology Review*. doi:10.1007/s10648-024-09871-4 | abstract only | relied on (one figure); full text not read |
| Lachner2022 | Lachner, A., Hoogerheide, V., van Gog, T., & Renkl, A. (2022). Learning-by-teaching without audience presence or interaction: when and why does it work? *Educational Psychology Review* 34, 575–607. | read in full | |
| RoscoeChi2008 | Roscoe, R. D., & Chi, M. T. H. (2008). Tutor learning: the role of explaining and responding to questions. *Instructional Science* 36, 321–350. | read in full | |
| RoscoeChi2007 | Roscoe, R. D., & Chi, M. T. H. (2007). Understanding tutor learning. *Review of Educational Research* 77, 534–574. | read in part | |
| Chase2009 | Chase, C. C., Chin, D. B., Oppezzo, M. A., & Schwartz, D. L. (2009). Teachable agents and the protégé effect. *Journal of Science Education and Technology* 18(4), 334–352. | read in part | |
| Shahriar2024 | Shahriar, T., & Matsuda, N. (2024). Adaptive follow-up questions facilitate tutor learning with effective time-on-task. AIED 2024. <https://par.nsf.gov/servlets/purl/10637589> | read in part | |
| ChenE2026 | Chen, E., and others (2026). Practice less, explain more: LLM-supported self-explanation improves explanation quality on transfer problems in calculus. arXiv:2604.00142. | read in part | preprint |
| Schmucker2024 | Schmucker, R., Xia, M., Azaria, A., & Mitchell, T. (2024). Ruffle&Riley: insights from designing and evaluating a large language model-based conversational tutoring system. AIED 2024; arXiv:2404.17460. | read in part | |
| ChenWei2024 | Chen, A., Wei, Y., Le, H., & Zhang, Y. (2024). Learning-by-teaching with ChatGPT. arXiv:2412.15226. | read in part | statistics internally inconsistent; given no weight |
| Jin2024 | Jin, H., Lee, S., Shin, H., & Kim, J. (2024). Teach AI how to code: using large language models as teachable agents for programming education. CHI 2024; arXiv:2309.14534. | read in part | |
| Music2025 | Jin, L., Lin, B., Hong, M., Zhang, K., & So, H.-J. (2025). LLM-powered teachable agent in music education. arXiv:2504.00636. | read in part | given no weight (attrition and counts) |
| (via Lachner2022) | Hoogerheide, Renkl and others (2020, unpublished): a silent real listener impaired transfer; Lachner & Neuburg (2019): feedback on written explanations; Lachner and others (2021). | known only from another source's account | |
| (via Kobayashi2019F, ChiWylie2014, Thurn2023) | Coleman, Brown & Rivkin (1997); Hausmann, van de Sande & VanLehn (2008); Menekse and others (2013); Ito & Kakihana (2009). | known only from another source's account | |

### 10.3 Follow-up questioning and what written work hides

| Key | Source | How read | Flag |
|---|---|---|---|
| Davidovich2008 | Davidovich, B. M., Pushkar, P. E., & Chekanov, Yu. V. *Mathematical analysis at School 57: a four-year course* (in Russian). Moscow: MCCME. <https://old.mccme.ru//free-books//57/davidovich.pdf> | read in part (preface, "How we teach", two commentary passages; translations ours) | digits lost in the text layer, so counts are not given |
| Kovaldji2015 | Kovaldji, A. K., & Kanel-Belov, A. Ya. (2015). Mathematics lessons: sheets and dialogue (in Russian). arXiv:1502.01893. | read in part | |
| Erlwanger1973 | Erlwanger, S. H. (1973). Benny's conception of rules and answers in IPI mathematics. *Journal of Children's Mathematical Behavior* 1, 7–26. Third-party scan. | read in part | |
| Jeong1997 | Jeong, H., Siler, S., & Chi, M. T. H. (1997). Can tutors diagnose students' understanding? *Proceedings of the 19th Annual Conference of the Cognitive Science Society*, 959 (one-page paper). | read in full | |
| IannoneSimpson2015 | Iannone, P., & Simpson, A. (2015). Students' views of oral performance assessment in mathematics. *Assessment & Evaluation in Higher Education* 40(7). Author's manuscript, <https://ueaeprints.uea.ac.uk/id/document/10955> | read in part | |
| Iannone2020 | Iannone, P., Czichowsky, C., & Ruf, J. (2020). The impact of high stakes oral performance assessment on students' approaches to learning. *Educational Studies in Mathematics* 103(3), 313–337. | read in full | |
| Huxham2012 | Huxham, M., Campbell, F., & Westwood, J. (2012). Oral versus written assessments: a test of student performance and attitudes. *Assessment & Evaluation in Higher Education* 37(1), 125–136. Uncorrected proof. | read in part | |
| Falmagne2007 | Falmagne, J.-C., Cosyn, E., Doble, C., and others (2007). Assessing mathematical knowledge in a learning space: validity and/or reliability. <https://www.stat.cmu.edu/~brian/NCME07/Validity_in_L_Spaces.pdf> | read in part | authors are the system's developers |
| Ipeirotis2026 | Ipeirotis, P., & Rizakos, K. (2026). Scalable and personalized oral assessments using voice AI. arXiv:2603.18221. | read in part | |
| Lee2025 | Lee, J., and others (2025). Socratic Mind: impact of a novel GenAI-powered assessment tool on student learning and higher-order thinking. arXiv:2509.16262. | read in part | |
| Church2025 | Church, I. M., Drake, L., & Harris, M. (2025). Using LLMs to support assessment of student work in higher education: a viva voce simulator. arXiv:2511.05530. | read in part | no data |
| Kaufmann2024 | Kaufmann, E. (2024). Teachers' judgment accuracy: a replication check by psychometric meta-analysis. *PLOS ONE*. PMC11271880. | read in part | |
| MejiaRamos2012 | Mejía-Ramos, J. P., Fuller, E., Weber, K., Rhoads, K., & Samkoff, A. (2012). An assessment model for proof comprehension. *Educational Studies in Mathematics* 79, 3–18. | search snippet only | not relied on; the owner may wish to fetch it |
| IannoneSimpson2012 | Iannone, P., & Simpson, A. (2012). Oral assessment in mathematics: implementation and outcomes. *Teaching Mathematics and its Applications* 31(4). | not read (three routes refused) | the outcome paper for IannoneSimpson2015; the owner may wish to fetch it |
| Ashwin2005 | Ashwin, P. (2005). Variation in students' experiences of the "Oxford tutorial". *Higher Education* 50, 631–644. | abstract only | not relied on |
| (via Iannone2020) | Alcock & Weber (2010), the "Carla" case; Schoultz, Säljö & Wyndhamn (2001); Stylianides (2019); Videnovic (2017). | known only from another source's account | |

### 10.4 Persistence and distance and open education

| Key | Source | How read | Flag |
|---|---|---|---|
| Bernard2009 | Bernard, R. M., Abrami, P. C., Borokhovski, E., Wade, C. A., Tamim, R. M., Surkes, M. A., & Bethel, E. C. (2009). A meta-analysis of three types of interaction treatments in distance education. *Review of Educational Research* 79(3), 1243–1289. doi:10.3102/0034654309333844 | abstract only (overall figure); the split by type is search snippet only | **relied on for direction only; full text not read; the owner should fetch it.** The ticket names it as a starting point. |
| Bernard2004 | Bernard, R. M., and others (2004). How does distance education compare with classroom instruction? *Review of Educational Research* 74(3), 379–439. Author preprint: <https://www.rochester.edu/warner/lida/wp-content/uploads/2022/10/Bernard-2004-Full-Text.pdf> | read in part | |
| Borokhovski2012 | Borokhovski, E., Tamim, R., Bernard, R. M., Abrami, P. C., & Sokolovskaya, A. (2012). Are contextual and designed student–student interaction treatments equally effective in distance education? *Distance Education* 33(3), 311–329. | abstract only; numbers known only from Borokhovski2016 | relied on; full text not read |
| Borokhovski2016 | Borokhovski, E., Bernard, R. M., Tamim, R. M., Schmid, R. F., & Sokolovskaya, A. (2016). Technology-supported student interaction in post-secondary education: a meta-analysis of designed versus contextual treatments. *Computers & Education* 96, 15–28. | read in part | |
| Simpson2008 | Simpson, O. (2008). Motivating learners in open and distance learning: do we need a new theory of learner support? *Open Learning* 23(3), 159–170. Preprint: <https://london.ac.uk/sites/default/files/cde/cde-motivation-for-learning.pdf> | read in full | the method of assignment in the trials is not stated; Simpson2004 would say |
| Inkelaar2015 | Inkelaar, T., & Simpson, O. (2015). Challenging the "distance education deficit" through "motivational emails". *Open Learning* 30(2), 152–163. Preprint: <https://london.ac.uk/sites/default/files/cde/cde-motivational-emails.pdf> | read in full | |
| Simpson2004 | Simpson, O. (2004). The impact on retention of interventions to support distance learning students. *Open Learning* 19(1). | abstract only | the owner may wish to fetch it (design of the phone-call trials) |
| Simpson2013 | Simpson, O. (2013). Student retention in distance education: are we failing our students? *Open Learning* 28(2), 105–119. | abstract only | |
| Boyle2010 | Boyle, F., Kwon, J., Ross, C., & Simpson, O. (2010). Student–student mentoring for retention and engagement in distance education. *Open Learning* 25(2), 115–130. | abstract only | not relied on |
| LiWong2019 | Li, K. C., & Wong, B. T.-M. (2019). Factors related to student persistence in open universities: changes over the years. *IRRODL* 20(4). | read in part | |
| Calvert2016 | Calvert, C., Hilliam, R., & Coleman, J. (2016). Improving retention for all students, studying mathematics as part of their chosen qualification, by using a voluntary diagnostic quiz. *MSOR Connections* 14(3). | read in full | |
| Zhang2017 | Zhang, D. J., Allon, G., & Van Mieghem, J. A. (2017). Does social interaction improve learning outcomes? Evidence from field experiments on massive open online courses. *Manufacturing & Service Operations Management* 19(3), 347–367. Accepted manuscript. | read in part (all of design, results and conclusion) | |
| Reich2019 | Reich, J., & Ruipérez-Valiente, J. A. (2019). The MOOC pivot. *Science* 363(6423), 130–131. Post-print with supplement. | read in full | |
| Kizilcec2020 | Kizilcec, R. F., and others (2020). Scaling up behavioral science interventions in online education. *PNAS* 117(26), 14900–14905. PMC7334459. | read in part | |
| Kulkarni2015 | Kulkarni, C., Cambre, J., Kotturi, Y., Bernstein, M. S., & Klemmer, S. (2015). Talkabout: making distance matter with small groups in massive classes. CSCW 2015. | abstract only | not relied on |
| Tough1971 | Tough, A. (1971). *The Adult's Learning Projects*. <http://ieti.org/tough/books/alp.htm> | read in part (pages 1–6, 93–107, from page images) | the description of the samples was not read |
| Brookfield1980 | Brookfield, S. D. (1980). *Independent Adult Learning*. PhD thesis, University of Leicester. <https://figshare.le.ac.uk/articles/thesis/Independent_Adult_Learning/10107698> | read in part | |
| Kember1989, LeeChoi2011, Rovai2003, Putra1993 | Models and reviews of drop-out in distance and online education. | abstract only, snippet only, or not read | not relied on except Putra1993 and Kember1989 for "goal commitment" as a named factor |

### 10.5 Solitude and the costs of groups

| Key | Source | How read | Flag |
|---|---|---|---|
| Springer1999 | Springer, L., Stanne, M. E., & Donovan, S. S. (1999). Effects of small-group learning on undergraduates in science, mathematics, engineering, and technology: a meta-analysis. *Review of Educational Research* 69(1), 21–51. Read from a copy at warwick.ac.uk after the upenn.edu copy refused. | read in part (one page cropped in the text layer) | |
| Lou2001 | Lou, Y., Abrami, P. C., & d'Apollonia, S. (2001). Small group and individual learning with technology: a meta-analysis. *Review of Educational Research* 71(3), 449–521. | read in part | |
| Alcock2020 | Alcock, L., Hernandez-Martinez, P., Godwin Patel, A., & Sirl, D. (2020). Study habits and attainment in undergraduate mathematics: a social network analysis. *JRME* 51(1), 26–49. | abstract only (the abstract does not give the result) | **matters; not read; the owner should fetch it.** It is the study nearest the audience's discipline on whether solitary or collaborative study predicts attainment. |
| Alcock2016 | Alcock, L., Hernandez-Martinez, P., & Godwin Patel, A. (2016). Study habits in undergraduate mathematics: a social network analysis. PME 40. | read in full | |
| Burgoyne2019 | Burgoyne, A. P., Nye, C. D., Macnamara, B. N., Charness, N., & Hambrick, D. Z. (2019). The impact of domain-specific experience on chess skill: reanalysis of a key study. *American Journal of Psychology* 132(1), 27–38. | read in full | whether "serious study" meant study alone is not stated in it (Charness2005 not read) |
| Ericsson1993 | Ericsson, K. A., Krampe, R. T., & Tesch-Römer, C. (1993). The role of deliberate practice in the acquisition of expert performance. *Psychological Review* 100(3), 363–406. | read in part | |
| Macnamara2019 | Macnamara, B. N., & Maitra, M. (2019). The role of deliberate practice in expert performance: revisiting Ericsson, Krampe & Tesch-Römer (1993). *Royal Society Open Science* 6, 190327. | read in part | |
| Kirschner2009 | Kirschner, F., Paas, F., & Kirschner, P. A. (2009). A cognitive load approach to collaborative learning. *Educational Psychology Review* 21, 31–42. | read in part | |
| Kirschner2011 | Kirschner, F., Paas, F., & Kirschner, P. A. (2011). Task complexity as a driver for collaborative learning efficiency. *Applied Cognitive Psychology* 25(4), 615–624. | read in part | |
| Retnowati2017 | Retnowati, E., Ayres, P., & Sweller, J. (2017). Can collaborative learning improve the effectiveness of worked examples in learning mathematics? *Journal of Educational Psychology* 109(5), 666–679. | abstract only | relied on for direction only |
| Retnowati2018 | Retnowati, E., Ayres, P., & Sweller, J. (2018). Collaborative learning effects when students have complete or incomplete knowledge. *Applied Cognitive Psychology* 32(6). | abstract only | relied on for direction only |
| Karau1993 | Karau, S. J., & Williams, K. D. (1993). Social loafing: a meta-analytic review and theoretical integration. *Journal of Personality and Social Psychology* 65(4), 681–706. | read in part | |
| Mullen1991 | Mullen, B., Johnson, C., & Salas, E. (1991). Productivity loss in brainstorming groups. *Basic and Applied Social Psychology* 12(1), 3–23. | abstract only | direction only |
| Marion2016 | Marion, S. B., & Thorley, C. (2016). A meta-analytic review of collaborative inhibition and postcollaborative memory. *Psychological Bulletin* 142(11), 1141–1164. Submitted manuscript. | read in part | |
| Kalyuga2007 | Kalyuga, S. (2007). Expertise reversal effect and its implications for learner-tailored instruction. *Educational Psychology Review* 19, 509–539. | read in part | |
| Evans2022 | Evans, T., & Dietrich, H. (2022). Inquiry-based mathematics education: a call for reform in tertiary education seems unjustified. arXiv:2206.12149. | read in full (its figures for Alfieri2011 are second-hand) | |
| Alfieri2011 | Alfieri, L., Brooks, P. J., Aldrich, N. J., & Tenenbaum, H. R. (2011). Does discovery-based instruction enhance learning? *Journal of Educational Psychology* 103(1). | known only from another source's account (Evans2022) | |
| Pai2015 | Pai, H.-H., Sears, D. A., & Maeda, Y. (2015). Effects of small-group learning on transfer: a meta-analysis. *Educational Psychology Review* 27, 79–102. | abstract only (of the dissertation) | direction only |
| Laursen2014 | Laursen, S. L., Hassi, M.-L., Kogan, M., & Weston, T. J. (2014). Benefits for women and men of inquiry-based learning in college mathematics. *JRME* 45(4). | abstract only | not relied on |
| NokesMalach2015 | Nokes-Malach, T. J., Richey, J. E., & Gadgil, S. (2015). When is it better to learn together? *Educational Psychology Review* 27, 645–656. | not read | the main review of when collaboration helps; the owner may wish to fetch it |

### 10.6 Difficulty, being stuck and another route

| Key | Source | How read | Flag |
|---|---|---|---|
| KornellBjork2007 | Kornell, N., & Bjork, R. A. (2007). The promise and perils of self-regulated study. *Psychonomic Bulletin & Review* 14(2), 219–224. | read in full | |
| MetcalfeKornell2005 | Metcalfe, J., & Kornell, N. (2005). A region of proximal learning model of study time allocation. *Journal of Memory and Language* 52, 463–477. | read in part | not relied on |
| BjorkDunloskyKornell2013 | Bjork, R. A., Dunlosky, J., & Kornell, N. (2013). Self-regulated learning: beliefs, techniques, and illusions. *Annual Review of Psychology* 64, 417–444. | read in part | |
| Karich2014 | Karich, A. C., Burns, M. K., & Maki, K. E. (2014). Updated meta-analysis of learner control within educational technology. *Review of Educational Research* 84(3). | abstract only | relied on; full text not read |
| Carolan2014 | Carolan, T. F., Hutchins, S. D., Wickens, C. D., & Cumming, J. M. (2014). Costs and benefits of more learner freedom. *Human Factors* 56(5). | abstract only | relied on; full text not read |
| Corbalan2008 | Corbalan, G., Kester, L., & van Merriënboer, J. J. G. (2008). Selecting learning tasks: effects of adaptation and shared control on learning efficiency and task involvement. *Contemporary Educational Psychology* 33(4), 733–756. Author version. | read in part | |
| Aleven2003 | Aleven, V., Stahl, E., Schworm, S., Fischer, F., & Wallace, R. (2003). Help seeking and help design in interactive learning environments. *Review of Educational Research* 73(3), 277–320. | search snippet only | not relied on |
| Aleven2016 | Aleven, V., Roll, I., McLaren, B. M., & Koedinger, K. R. (2016). Help helps, but only so much. *International Journal of Artificial Intelligence in Education* 26, 205–223. Third-party copy of the published PDF. | read in full | |
| RollHelpTutor2010 | Roll, I., Aleven, V., McLaren, B. M., & Koedinger, K. R. (2011). Improving students' help-seeking skills using metacognitive feedback in an intelligent tutoring system. *Learning and Instruction* 21(2). Author manuscript. | read in part | |
| Roll2014 | Roll, I., Baker, R. S., Aleven, V., & Koedinger, K. R. (2014). On the benefits of seeking (and avoiding) help in online problem-solving environments. *Journal of the Learning Sciences* 23(4), 537–560. | read in part | |
| Baker2004 | Baker, R. S., Corbett, A. T., Koedinger, K. R., & Wagner, A. Z. (2004). Off-task behavior in the Cognitive Tutor classroom: when students "game the system". CHI 2004. | read in part | |
| SchwormRenkl2006 | Schworm, S., & Renkl, A. (2006). Computer-supported example-based learning: when instructional explanations reduce self-explanations. *Computers & Education*. | known only from another source's account (Aleven2016) | relied on (one sentence) |
| SinhaKapur2021 | Sinha, T., & Kapur, M. (2021). When problem solving followed by instruction works: evidence for productive failure. *Review of Educational Research* 91(5), 761–798. | read in part | |
| Zhang2019 | Zhang, C., and others (2019). Early detection of wheel-spinning. ERIC ED594575. | read in part | not relied on beyond the definition |
| RJStar2009 | Rittle-Johnson, B., & Star, J. R. (2009). Compared to what? *Journal of Educational Psychology* 101(3), 529–544. Author manuscript. | read in part | |
| RJStarDurkin2017 | Rittle-Johnson, B., Star, J. R., & Durkin, K. (2017). The power of comparison in mathematics instruction: experimental evidence from classrooms. In *Mathematical Cognition and Learning* 3, 273–296. Author manuscript. | read in part | |
| RJStarDurkin2020 | Rittle-Johnson, B., Star, J. R., & Durkin, K. (2020). How can cognitive science research help improve education? *Current Directions in Psychological Science*. Author manuscript. | read in part | |
| Durkin2017 | Durkin, K., Star, J. R., & Rittle-Johnson, B. (2017). Using comparison of multiple strategies in the mathematics classroom. *ZDM* 49. | not read | not relied on |

### 10.7 Peers at a distance and as judges

| Key | Source | How read | Flag |
|---|---|---|---|
| JonesAlcock2014 | Jones, I., & Alcock, L. (2014). Peer assessment without assessment criteria. *Studies in Higher Education* 39(10), 1774–1787. Accepted manuscript. | read in full | |
| Davies2020 | Davies, B., Alcock, L., & Jones, I. (2020). Comparative judgement, proof summaries and proof comprehension. *Educational Studies in Mathematics* 105, 181–197. | read in part | |
| JonesSwanPollitt2015 | Jones, I., Swan, M., & Pollitt, A. (2015). Assessing mathematical problem solving using comparative judgement. *IJSME* 13. | known only from another source's account | not relied on |
| Double2020 | Double, K. S., McGrane, J. A., & Hopfenbeck, T. N. (2020). The impact of peer assessment on academic performance: a meta-analysis of control group studies. *Educational Psychology Review* 32, 481–509. | abstract only | relied on; full text not read |
| Li2020 | Li, H., Xiong, Y., Hunter, C. V., Guo, X., & Tywoniw, R. (2020). Does peer assessment promote student learning? A meta-analysis. *Assessment & Evaluation in Higher Education* 45(2). | abstract only | not relied on |
| Kulkarni2013 | Kulkarni, C., and others (2013). Peer and self assessment in massive online classes. *ACM TOCHI* 20(6). | read in part | |
| Piech2013 | Piech, C., and others (2013). Tuned models of peer assessment in MOOCs. EDM 2013; arXiv:1307.2579. | read in part | |
| Sajjadi2016 | Sajjadi, M. S. M., Alamgir, M., & von Luxburg, U. (2016). Peer grading in a course on algorithms and data structures. Learning@Scale 2016; arXiv:1506.00852. | read in part | |
| MartinPease2013 | Martin, U., & Pease, A. (2013). What does MathOverflow tell us about the production of mathematics? arXiv:1305.0904. | read in part | |
| Tausczik2014 | Tausczik, Y. R., Kittur, A., & Kraut, R. E. (2014). Collaborative problem solving: a study of MathOverflow. CSCW 2014. | read in part | |
| PolymathRetro2014 | Polymath, D. H. J. (2014). The "bounded gaps between primes" Polymath project: a retrospective. arXiv:1409.8361. | read in part (expert testimony) | |
| Kloumann2016 | Kloumann, I., Tan, C., Kleinberg, J., & Lee, L. (2016). Internet collaboration on extremely difficult problems. WWW 2016. | abstract only | not relied on |
| HsuMurphyTreisman2008 | Hsu, E., Murphy, T. J., & Treisman, U. (2008). Supporting high achievement in introductory mathematics courses: what we have learned from 30 years of the Emerging Scholars Program. In *Making the Connection*, MAA Notes 73. | read in part | |
| FullilovTreisman1990 | Fullilove, R. E., & Treisman, P. U. (1990). Mathematics achievement among African American undergraduates at the University of California, Berkeley. *Journal of Negro Education* 59(3). | abstract only | not relied on |
| Zhou2023 | Zhou, X., Li, Q., Xu, D., Holton, A., & Sato, B. K. (2023). The promise of using study-together groups to promote engagement and performance in online courses. *Internet and Higher Education* 59, 100922. | read in part | |

### 10.8 Mathematicians and persistence over years

| Key | Source | How read | Flag |
|---|---|---|---|
| CGS2008 | Sowell, R., Zhang, T., Bell, N., & Redd, K. (2008). *Ph.D. Completion and Attrition: Analysis of Baseline Demographic Data from the Ph.D. Completion Project.* Council of Graduate Schools. | read in part | |
| Ma2018 | Ma, T., and others (2018). Admission predictors for success in a mathematics graduate program. arXiv:1803.00595. | read in part | not relied on (its mathematics-only figure is second-hand) |
| Stoa2022 | Stoa, R. (2022). *Alone again, naturally? Loneliness and performance among STEM graduate students.* MS thesis, Colorado State University. | read in part | |
| Herzig2002 | Herzig, A. H. (2002). Where have all the students gone? *Educational Studies in Mathematics* 50(2), 177–212. | search snippet only | not relied on; the owner may wish to fetch it |
| Herzig2004 | Herzig, A. H. (2004). Becoming mathematicians: women and students of color choosing and leaving doctoral mathematics. *Review of Educational Research* 74(2), 171–214. | abstract only | relied on (one clause); full text not read |
| Golde2005 | Golde, C. M. (2005). The role of the department and discipline in doctoral student attrition. *Journal of Higher Education* 76(6), 669–700. | abstract only | relied on (one clause); full text not read |
| Burton1999 | Burton, L. Interviews with 70 research mathematicians, reported in *For the Learning of Mathematics* 19(2) (1999) and in an online paper in progress in the *Philosophy of Mathematics Education Journal* 12, which asks not to be quoted; it is paraphrased here. | read in full (the online paper); the journal paper known only from extracts | |
| WeberMejia2011 | Weber, K., & Mejía-Ramos, J. P. (2011). Why and how mathematicians read proofs: an exploratory study. *Educational Studies in Mathematics* 76(3). Preprint. | read in part | |
| WilkersonJerde2011 | Wilkerson-Jerde, M. H., & Wilensky, U. J. (2011). How do mathematicians learn math? *Educational Studies in Mathematics* 78(1), 21–43. | read in part | |
| King1991 | King, A. C., Haskell, W. L., Taylor, C. B., Kraemer, H. C., & DeBusk, R. F. (1991). Group- vs home-based exercise training in healthy older men and women. *JAMA* 266(11). | abstract only | relied on as a cross-domain analogue; full text not read |
| King1995 | King, A. C., and others (1995). Long-term effects of varying intensities and formats of physical activity on participation rates. *Circulation* 91(10). | abstract only | as above |

### 10.9 Other reports of this wave

| Key | Source | How read |
|---|---|---|
| Scouting | Scouting report: fields missing from the list (`docs/research/scouting.md`), sections 1, 2, 3.1.11, 3.1.21 and 5. | read in part |
| CaseStudy | First case study: a finite product of compact spaces is compact (`docs/research/case-study-finite-products-compact.md`), summary, F6, F7, F13, sections 5.1, 5.9 to 5.11, 5.14. | read in part |

## 11. Objections and answers

The attack has not yet run. This section will record each objection and its answer.

## 12. How the report was made

**Phases.**

1. *Orientation* (main session): the brief, the vision statement, the index, the scouting report (sections 1, 2, 3.1.11, 3.1.21 and 5) and the case study (summary, F6, F7, F13, sections 5.1, 5.9 to 5.11 and 5.14).
2. *Sweep* (workflow run wf_9986de3f-843): five strand agents, at most four at once, each searching, downloading and reading sources and writing notes with verbatim quotes and line references: S1 tutoring and step-level feedback; S2 explaining; S3 persistence and distance education; S4 follow-up questioning; S5 the case for solitude, briefed to argue that side.
3. *Completeness critic and gap-fill* (workflow run wf_990c3ba2-844): one critic read all five notes without searching, listed gaps and shaky claims, and named one further gap; then three gap-fill agents: G1 difficulty, being stuck and another route; G2 peers at a distance and as judges; S6 mathematicians and persistence over years (the critic's gap).
4. *Draft* (main session), from the notes, with the critic's corrections applied.
5. *Attack*: [ATTACK]
6. *Corrections and answers* (main session), and a check that every correction marked as made appears in the body.

**What was refused or failed.** No web search was refused in any stage. Many fetches failed: publisher sites behind bot challenges or paywalls (SAGE, Wiley, ACM, Springer PDFs, PNAS), repositories behind Cloudflare (core.ac.uk, several worktribe repositories, the Open University's repository), and an author's pages behind a sign-in. Each agent's notes record host, status and time. As a result Bernard2009, VanLehn2011 and Alcock2020, three sources that matter, were not read (section 9).

**Cost record.** [COST]
