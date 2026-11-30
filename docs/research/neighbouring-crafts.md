<!-- STATE
Milestone: first draft from the sweep notes (30 November 2026, about 23:40 UTC). Session started about 22:15 UTC.
Done: plan; sweep workflow wf_78c91f82-742 (4 agents: S1 chess and Go, S2 music sport martial arts, S3 professions beside machines, S4 puzzle design and problem sheets; about 1.05M subagent tokens, 50 searches, no refused search). Main session read Linehan 2014 in full and spot-checked nine figures against the saved texts.
Running: deep-read workflow wf_9f11fd75-d35 (3 agents: D1 chess and Go sources that were blocked; D2 machine-timing sources and proof-checker studies; D3 subgoal labels, problem-sheet front matter, Duke 2009, variation teaching).
Next: fold deep-read results into the body; push; attack (4 fresh agents, given this file and the saved source texts); answer objections; re-check corrections; final.
Scratch notes live in the session scratchpad only (sweep/S1-S4.md, D1-D3.md, src/). A fresh session cannot reuse them; it should take this file as the record and rerun only the deep read and the attack.
Ledger: agent runs 7 (4 sweep, 3 deep read; at most 4 at once); web searches 1 main + 50 sweep; refusals: none of searches; many fetches blocked (section 9).
-->

# Field J report

Neighbouring crafts that train technique apart from repertoire, or train people beside stronger machines, surveyed for Archē. Ticket #23, first research wave, round one. Written on 30 November 2026 by an unattended session. **Draft: not yet attacked.**

**How to read it.** Section 1 is for the owner. Section 2 gives the labels. Section 3 gives the findings, each with its grade. Section 4 answers the three questions the ticket added. Section 5 answers the case study's ten questions for field J. Section 6 gives the verdict on each hypothesis touched. Section 7 says what was left out. Section 8 records the attack and the answers. Section 9 lists every source and how it was read. Section 10 says how the report was made.

## 1. Summary for the owner

*To be rewritten after the attack.*

**What was done.** Four agents swept chess and Go; music, sport and judo; professions and learners beside stronger machines; and puzzle-game design with mathematical problem sheets. About sixty sources were met; most of the load-bearing ones were downloaded and read in full or in part. No source studied the fixed audience. Almost nothing here is about proofs; every step from a craft to proving is our own inference.

**Findings, what each means, and confidence.**

1. *Every craft found practises technique beside whole performances, and judges progress in the whole performance, not in the drill* (J1; H3, H17, H22). Archē should not credit a technique from technique exercises alone. Medium (testimony and observation).
2. *Crafts name a small, drafted set of techniques, give a name and a drill more readily than a page, and live with unnamed moves* (J2; Q18; H3, H4). No craft gives every move a unit. Medium for the pattern; low for carrying it to proofs.
3. *A technique's page can be computed from tagged instances, but computed orders need an editor's weights* (J3; Q19, Q161; H4, H16). Low to medium.
4. *Naming the technique before the attempt is a strong hint; crafts teach with the label and test choice without it* (J4; H3, H18, H20, H22). H3's "every exercise shows where else its techniques appear" should act after the attempt, and H3 lacks a fourth way of understanding a technique: calling it up unprompted. Medium.
5. *The puzzle-game order (introduce alone, practise, combine, escalate) is documented, never tested; problem sheets share its shape but organise by topic and theorem* (J5; H3, H18). Medium that no test exists.
6. *Crafts teach a technique through its failures and a late twist* (J6; H1, H3, H4). Low to medium.
7. *Beside superhuman engines, professional Go play improved sharply and chess play modestly, measured with the machine absent* (J7; H8, H20, P3). The mechanism is unobserved. Medium in Go, low on mechanism.
8. *A machine that hands out answers during practice raises practice scores and lowers unaided skill; one that withholds answers avoided the harm; learners did not notice either way* (J8; H19, H20, H22, P3). Medium; short-term only.
9. *Attempt first, then a verdict on the learner's own work with an explanation, taught most; an alternative answer offered after the attempt taught no more than bare feedback* (J9; H18, H20, Q29). Low to medium.
10. *Beside automation, choosing and monitoring decay while execution holds; experts defer to wrong machine advice* (J10; H8, H10, H23). Low to medium.
11. *In every craft a person opposite the learner does jobs the hypotheses assign to no one: judging readiness from whole work, the adversarial oral check, the next hint, the explanation* (J11; H19, H20, H22, H24; ticket's question on the person opposite). Stand-ins exist for some jobs, none for the oral check. Medium.

**What stays unknown.** No controlled study compares technique drill with whole performance in chess, Go or music; none tests the puzzle-game order on learning; no study of learning beside a machine lasts beyond weeks; none studies adults who study for years for its own sake.

**Ideas not considered before.** A fifth facet of technique understanding (unprompted call-up). An attempt-first rule for every machine output. A teachability test for admitting a technique unit. "Find the mistake" items as standard parts of a technique. Problems held back unlabelled to measure selection.

## 2. Labels and grading

- **H1–H27** are the hypotheses of the vision statement. **P1–P9** are its nine unruled proposals, numbered as in the case study (its section 1.2): P1 no points or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made, not when a learner acts; P4 three content states; P5 a unit is one thing of one kind, with explanations, examples and exercises attached and the lesson computed; P6 every connection carries a checkable reason; P7 estimated hours stay out of the daily view; P8 alternative formal proofs in Archē's own Lean project; P9 gaps on routes set the build order.
- **J1–J11** are this report's findings. **Q18, Q19, …** are the case study's questions (its section 5).
- **Kind of evidence:** controlled study (an experiment with a comparison group; "meta-analysis" when many are pooled); observation (no manipulation, including analysis of games, archives, code or course materials); expert testimony (a practitioner's or designer's account, a narrative review, a method's own literature); our own inference.
- **Who was studied:** school pupils, undergraduates, mathematicians, or "other:" with the exact population. No source studied the fixed audience: adults who study proof-based mathematics for years for its own sake. So every step from a source to Archē is our own inference, even where not marked.
- **Technique, repertoire.** In this report a *technique* is a named, reusable move (a chess fork, a judo throw, a proof by induction); *repertoire* is the stock of whole pieces a practitioner can perform (games, pieces of music, bouts, proofs of theorems). A *drill* practises a technique apart from a whole piece.
- **How a source was read** (section 9): read in full; read in part (which parts); abstract only; search snippet only; summary only (fetch tool: a model's account of a page, not the page); known only from another source's account; recalled, not opened. "Read" means an agent downloaded the file and read the extracted text. No label was raised after the fact.
- **Effect sizes.** *d* or *SMD* is a difference between groups in standard deviations: about 0.2 is small, 0.5 medium, 0.8 large. *r* is a correlation from −1 to 1. *β* is a regression coefficient. *ES* is an effect size as the source reports it.

## 3. Findings

### J1. Every craft found practises technique beside whole performances, and judges progress in the whole performance

**Found.**

- *Chess.* The Steps Method, a six-step Dutch course used with club players, teaches one tactical subject per lesson with a workbook page of twelve puzzles, alongside playing games. Its authors say a student moves on only when the lessons show in the student's own games: "When you notice a student implementing the learned knowledge into their games, they are ready for the next step"; "When a student only solves chess puzzles, but never plays games, he/she won't be able to implement the learned knowledge into their games". They add that "the stronger a player becomes the more effective it is to analyze his/her games" (ChessSteps).
- *Go.* At a Beijing professional-track academy, the daily schedule of a European participant held a rapid game, a league game, two problem tests and a review session, and an evening league game: technique beside about three whole games a day (Djepov2018). Go's traditional teaching resources are proverbs, life-and-death problems and game records (GoWiki).
- *Judo.* In 1895 and again in 1920 the Kōdōkan took single throws out of the pre-arranged forms (kata) into a graded teaching list (the gokyō), because starting "with a single throw that is broken up into pieces" taught better and the kata alone "are not sufficient for real randori" (free sparring). Throws are drilled singly and used freely in randori; kata are kept for principles such as distance and timing (DeCree2026).
- *Music.* Six artist-level trumpet players, filmed practising a passage, isolated small portions, "sometimes" only two notes, simplified them, and reinserted them; "expressive elements were present in every performance trial" (KillionDuke2025). The design asked for a passage, so it cannot show how experts divide time between exercises and repertoire. A concert pianist learning a Bach Presto attended to structure, then technique, then interpretation, then expression; a cellist in a companion study put interpretation first and technique last (Chaffin2004, Chaffin2009). Professionals marked more technical "performance cues" than students (38–72% of their cues), placed inside the piece (Chaffin2009; nine case studies, which its authors say allow no conclusions).
- *Sport.* The traditional order is "isolated drills before applying them into game-based settings". Game-centred approaches put games first. In a meta-analysis of 7 small studies, they improved in-game decision making (ES 0.89, 95% CI 0.12 to 1.65) without a significant difference in skill execution; heterogeneity was extreme and the evidence was graded low (AbadRobles2020, summary only; Breed2024, read in part).
- *Mathematics problem sheets.* In the Moscow "leaflet" system the whole piece is a theorem whose proof the pupil assembles; techniques are rarely practised apart (MCCME, read in part). Circle books give a few elementary techniques chapters of their own (parity, pigeonhole, invariants, induction) beside topic chapters (Fomin1996, contents only).

**Before, beside or after, and expertise.** Beside is universal in this material. Before occurs at first meeting (one subject per lesson in chess; single throws in judo; a piece's "ingredients" before the piece in one music method, MateosMoreno2024). After occurs in music, where technique is extracted from a piece being learned. On expertise, the sources say (testimony only): analysis of one's own games becomes more useful with strength (ChessSteps); professionals locate technique more finely inside pieces (Chaffin2009); circle teachers use more dialogue with beginners and more thematic sheets with stronger pupils (Kovaldzhi2015). No source measured how the share of drill changes with level; the one large chess dataset could not separate solitary study from tournament play as factors (Burgoyne2019).

**What it means for Archē.** A technique is shown in use, inside whole proofs, at every stage, not only drilled. The profile should not credit a technique from technique exercises alone; the crafts' test is use in whole work (H22, H17). Our inference: the nearest analogue of "own games" is the learner's own proofs of theorems, so the evidence that matters for a technique is its unprompted appearance in them.

[expert testimony and observation; other: club chess players, strong amateur Go players, judo teachers (historical), professional and student musicians, school and university physical-education pupils, Russian specialised-school pupils; H3, H17, H22; sources: ChessSteps, Djepov2018, GoWiki, DeCree2026, KillionDuke2025, Chaffin2004, Chaffin2009, MateosMoreno2024, AbadRobles2020, Breed2024, MCCME, Fomin1996, Kovaldzhi2015, Burgoyne2019]

**Confidence:** medium that "beside" is the norm; low on how it changes with expertise.

### J2. Crafts name a small, drafted set of techniques, give a name and a drill more readily than a page, and live with unnamed moves

**Found.**

- *Judo.* The teaching core was drafted by people: 42 throws in 1895, revised to 40 in 1920 by a committee of six senior students (eight dropped, six added), ordered by ease of falling for the partner, ease of application and low risk. Throws outside the core were later admitted by "naming" them: 17 "newly named techniques" in 1982, 2 in 1997, 1 in 2017, for 68 recognised throws. They were "mostly variations on existing techniques". The later categories have no teaching order: "It does not seem that pedagogical motives significantly infused the choice … nor how they are ordered". A scholar proposes 25 more (DeCree2026). Named principles such as unbalancing (kuzushi) and distance (ma-ai) get no list entry and are taught through kata. In the London 2012 Olympics, one throw family made 14.8% of scored throws (Sterkowicz2013).
- *Chess.* Lichess, the largest open puzzle library, lists 25 tactical motifs (14 "motifs" and 11 "advanced") and 19 named mate patterns. Every theme gets a practice set and a one-line description; only 21 themes have a linked study chapter, 17 of them among the 25 motifs (Lichess code, read in part). The Steps Method's second step has 13 single-subject lessons and 9 more in a supplementary book (ChessSteps).
- *Go.* The community's tesuji index lists about 25 to 30 named tactical moves, grouped by purpose, beside pages literally titled "Nameless tesuji" (GoSensei).
- *Mathematics.* A circle book gives five elementary techniques chapters of their own (Fomin1996). In a small experiment, the heuristic "subgoals" did not transfer: "merely a convenient label for a whole class of related but different skills" (Schoenfeld1979).
- *Machines.* AlphaZero's concepts were admitted as units for teaching only if a naive student network trained on a concept's example positions improved on unseen ones, and if the concept was new (Schut2023, read in part). That is a test for admitting a unit, applied to networks, not people.

**What it means for Archē.** On Q18, no craft gives every move a unit, and none lets the learner decide alone. The pattern is an editor-drafted core, a named tail admitted when a move is distinct and in use, a name and drill for many moves and a full page for some, and many moves left unnamed. Schoenfeld's failure suggests that a unit must be narrow enough to have a recognisable cue. The judo core is about 40 throws after a century; the chess motif list about 25. Our inference: a technique unit in Archē could be admitted by an editor on two tests (a recognisable cue; reach across areas), with a lighter tier of named tags below it.

[observation of documents and code, and expert testimony; other: judo syllabus (historical), Olympic judo athletes, Lichess puzzle library, Go reference community, chess course; one controlled study of 7 undergraduates; H3, H4, P5; sources: DeCree2026, Sterkowicz2013, Lichess, ChessSteps, GoSensei, Fomin1996, Schoenfeld1979, Schut2023]

**Confidence:** medium for the counts as of 30 November 2026; low for carrying the pattern to proofs.

### J3. A technique's page can be computed from tagged instances, but computed orders need an editor's weights

**Found.**

- Lichess tags puzzles by rules written in code: a fork, for example, is a move of the solver's piece that attacks more than one more valuable or undefended non-pawn piece. Of 58 declared tag kinds, rules assign 54; overloading is stubbed out. Most theme pages are the filtered set plus one line of text (Lichess). Where every tag on the site comes from, and how accurate the tags are, is not established.
- In a mathematics puzzle game, concepts were computed as short sequences of solution features and their combinations, and a partial order from inclusion set the next problem (Butler2015, read in part). The computed progression "takes much smaller steps" than the designer's and, when new concepts ran out, chose "very similar levels over and over". Designers re-weighted it. Over 2,377 web players, engagement did not differ, and the authors "cannot be sure the progression had any effect on player engagement at all". No learning was measured.
- The opposite pole: the Steps Method writes each lesson by hand, with goal, prior knowledge, demonstration, exercises and a "search strategy" for the subject (ChessSteps). Schoenfeld's heuristics were written as cue and action: "When we see an integer parameter, we should calculate the values and see what happens" (Schoenfeld1979).

**What it means for Archē.** On Q19, both forms exist and work at scale for different purposes: computed pages for drill sets over many instances, authored pages for teaching. Rule tagging is done once, when an item is made, which fits P3. On Q161, a computed order alone stalled and took tiny steps; an editor's weights shaped it. No source compares the two forms on learning.

[observation of code and documents; controlled study with engagement outcome only; other: Lichess puzzle library, web players of a mathematics puzzle game; undergraduates (Schoenfeld); H4, H16, P3, P5; sources: Lichess, Butler2015, ChessSteps, Schoenfeld1979]

**Confidence:** low to medium.

### J4. Naming the technique before the attempt is a strong hint; crafts teach with the label and test choice without it

**Found.**

- Chess: "Solving a chess problem with a subject is significantly easier than a problem without." The Steps Method's mixed workbooks are "one big test to see if a student can implement the learned knowledge when no subject is given" (ChessSteps). Lichess offers single-theme sets and a "Healthy mix … Just like in real games" (Lichess).
- Russian circles: "a thematic sheet is in itself a strong hint" (I. S. Rubanov, quoted by Kovaldzhi2015, read in part, our translation).
- Interleaving research: "blocked practice allows students to infer the relevant concept or strategy needed to solve a problem before they even read the problem" (RohrerHartwig2023, read in full; they allow some blocked practice at first meeting). Their headline trial, 54 seventh-grade classrooms, gave 61% against 38% on a test one month later (known only from their account).
- Go: "playing joseki is easy [but] choosing the right one is hard"; "learning joseki loses two stones in strength" (GoWiki).
- Schoenfeld's seven undergraduates: named heuristics with cue overlays, practised in blocks, beat the same problems scrambled and unnamed (all four treated students outscored all three controls). Controls did not discover the techniques themselves. But knowing was not choosing: "the fact that a student knows how to use a strategy is no guarantee whatsoever that the student will indeed use it"; several posttest problems would "have gone unsolved" without a timed prompt to look at the list (Schoenfeld1979, read in full). The design confounds naming, cue overlay, blocking and a prompt at test.
- Sport separates "technical skill (isolated skill tests)" from "skill execution (in-game)" and "decision making", and teaching affects them differently (Breed2024, AbadRobles2020).

**What it means for Archē.** H3 says every proof and exercise shows where else its techniques appear. If the label is shown before the attempt, the exercise no longer practises or measures choosing. The crafts show the label after the attempt and keep unlabelled sets to test choice. H3's three ways of understanding (fluency; what it uses and illuminates; knowing it apart from neighbours) do not include *calling the technique up unprompted*, which Schoenfeld found separate from knowing it. Our inference: add that facet, measure it on unlabelled items, and record it apart from execution (Q23).

[expert testimony and controlled studies reported in a review; one small controlled study; school pupils, undergraduates, other: club chess players, Go players, Russian circle pupils, physical-education pupils; H3, H18, H20, H22; sources: ChessSteps, Lichess, Kovaldzhi2015, RohrerHartwig2023, GoWiki, Schoenfeld1979, Breed2024, AbadRobles2020]

**Confidence:** medium that labels give the technique away; low on the size of the effect for proofs.

### J5. The puzzle-game order is documented, never tested; problem sheets share its shape but organise by topic and theorem

**Found.**

- Linehan and others analysed play-through videos of Portal, Portal 2 (co-operative mode), Braid and Lemmings. One researcher counted, for each puzzle, the minimum number of player actions and whether each action was new (Linehan2014, read in full). In the first three games, "each of the main skills are introduced separately … through a simple puzzle that requires little more than the basic performance of the new skill"; then puzzles mix it "with previously learned skills", and complexity rises "until the point at which the next new skill is introduced". Lemmings differs: most of its eight skills appear in the first seven levels and are practised much later, and early levels restrict the player to one or two skills "so that the player is forced to solve the puzzle with that specific skill". The authors say plainly that whether this order is best "is an empirical question". No learning was measured.
- The follow-up watched 14 adults play Portal for 40 minutes. Some finished a level "accidentally" ("I don't know how I did it"), and a misunderstanding from an early level resurfaced later, despite a design meant to force the right move (Scozzi2017, read in full).
- Two targeted searches found no study that tests this order against another on learning or transfer. A randomised study of difficulty order on Rubik's cubes found nothing (d = 0.11, 133 adults, 12 minutes; Daniels2022), and fixed against free order of mini-games in a learning game made no difference in learning (Wang2019, reporting earlier work).
- Moscow leaflets have the same shape: each "begins with sufficiently simple problems" and rises to "difficulty peaks … one in the middle and the other at the end", and "each subsequent leaflet begins with easy problems". Their authors name the cost: the staircase "never reaches the really difficult things, no matter how many leaflets are covered" (MCCME). The circle book's foreword says "virtually any student can tackle the first few examples" (Fomin1996). The induction leaflet introduces the principle, proves it from well-ordering, gives "Find a mistake in the following proofs", uses it across graphs, geometry, number theory and inequalities, then gives strong induction as a sibling (MCCME).
- But the unit differs. A game introduces a *mechanic*; a leaflet introduces a *topic leading to a theorem*: "an outline of sorts for a mathematical paper of the definition-theorem-proof kind, in which the pupil is asked to fill in the missing proofs" (MCCME). Combining a new technique with earlier ones is the game designer's stated aim; it is not stated for the sheets.
- Designers' testimony adds a twist: Nintendo's four-panel structure (introduce, develop, a "change-up", conclude; Hayashida, via Kotaku), and Jonathan Blow's late puzzle where an established exemption does not hold (Blow2011).

**What it means for Archē.** Answering the ticket: the puzzle-game pattern matches problem sheets in shape, not in unit. Sheets organise by theorem and topic and give techniques their own unit only for a few elementary methods; that fits H3's ranking of techniques below theorems. For H18, the leaflet system is H18 done fully: pupils find the proofs of a course's theorems themselves. Its authors say it takes much time and cannot alone supply enough knowledge for serious mathematics; books and lectures follow. That supports H18's "some theorems, recommended", not "all". Scozzi's finding means that a checked solution shows that a proof works, not which technique the learner grasped (H20, H22).

[observation of games and course materials, expert testimony, two small or null controlled studies; other: four commercial games, 14 adult regular gamers, 133 university-community adults, middle-school pupils; Russian specialised-school and circle pupils; H3, H14, H16, H18, H20, H22; sources: Linehan2014, Scozzi2017, Daniels2022, Wang2019, MCCME, Fomin1996, Hayashida2012, Blow2011]

**Confidence:** medium that no test of the order exists (two searches); medium for the comparison of shape.

### J6. Crafts teach a technique through its failures and a late twist

**Found.** The induction leaflet asks the pupil to "Find a mistake" in three wrong inductions and tests well-ordering on the integers (MCCME). Blow tests each rule "with everything in your world" and ends a world with the one case where the regularity fails (Blow2011). Go keeps pages on wrong moves (anti-suji) and on near neighbours of tesuji (GoSensei). Chinese "teaching with variation" (bianshi) gives three kinds of problem set: one problem with one condition varied, one problem solved several ways, and several problems solved one way; the rule is to vary non-essential features and hold the essential ones, changing few things at a time (Jacques2018, LaiMurray). Its outcome evidence is an uncontrolled rise in pass rates in one district (known only from Jacques2018).

**What it means for Archē.** H1 asks a learner to know a result apart from its near neighbours; for techniques, the crafts do this with wrong uses and the case where the technique fails. The three bianshi sets map onto H3's "where else" (several problems, one method), H20's "other approaches" (one problem, several methods) and H1's near neighbours (one condition varied). On Q162, an entry should hold failures and non-instances.

[expert testimony and observation of materials; other: Russian specialised-school pupils, game designers, Go players; school pupils (bianshi); H1, H3, H4; sources: MCCME, Blow2011, GoSensei, Jacques2018, LaiMurray]

**Confidence:** low to medium (consensus of practice, no outcome test).

### J7. Beside superhuman engines, professional Go play improved sharply and chess play modestly, measured with the machine absent

**Found.**

- Go: decision quality of professional players, scored by an engine over 5.8 million moves, was flat for 66 years and rose after superhuman programs appeared in 2016–17. Novel moves, worse than average before (β = −0.608), became relatively better after (interaction β = 0.515). About 40% of human moves matched the engine; the other 60% also improved, and gains appeared after move 21, where 99% of positions are new, so memorising engine openings does not explain them all (Shin2023, read in full). A second study of 749,190 moves found a 30.5% improvement over the first 30 moves after a public superhuman program in 2017, larger for younger and weaker players; the age gap shrank over later moves (Choi2025, read in part). Players said that peer review of games "became almost meaningless" once the engine gave win probabilities.
- Chess: regional access to chess computers from 1970 to 2000 went with an annual rating about 11 points higher, only for players weaker than the machine of the day, and most where human partners were scarce; machine-trained players were worse at exploiting human blunders (Gaessler2023, working paper read in part). Among elite players, decision quality rose steadily for four decades, and neural-network engines had no significant effect on the best players (Bilalic2026, read in part).
- In all these studies, how players used the engine was not observed. In the Go academy, the teacher "shows first what he is thinking about and then afterwards he checks if AI agrees" (Djepov2018). A strong amateur warns that the engine "can lead you to misunderstand many many things, especially if you are not even a dan player yet".

**What it means for Archē.** Learning beside a stronger machine can carry over to unaided work, but the evidence is archival, the mechanism is unseen, and the benefit is largest for weaker players. Our inference for P3: the Go gains came through engines analysing each new game the learner plays, which is machine work at the moment of practice. A precomputed library cannot analyse a learner's own new proof; H20's checker can, and that is machine work at use, not at authoring. P3 and H20 conflict unless the check is cheap.

[observation (archival, natural experiments); other: professional Go players 1950–2021, rated chess players 1970–2000, elite chess players 1985–2021; expert testimony (Go academy); H8, H20, P3; sources: Shin2023, Choi2025, Gaessler2023, Bilalic2026, Djepov2018]

**Confidence:** medium that Go play improved; low on why.

### J8. A machine that hands out answers during practice raises practice scores and lowers unaided skill; one that withholds answers avoided the harm

**Found.**

- In a preregistered randomised trial with about 1,000 Turkish high-school pupils in four 90-minute sessions, a chat assistant that gave answers raised practice scores by 48% and lowered scores on the closed-book exam that followed by 17% of the control mean (−0.054 against 0.321). A version that held the teacher's solutions and was told to give hints, not answers, raised practice scores by 127% and left the exam unchanged (−0.004, not significant). Pupils in neither arm perceived the difference; the hint arm thought it had done better (Bastani2025, read in full).
- 52 professional programmers learning a new library with an assistant that could write the code scored 15.4% lower on a quiz without it (d = 0.738), and were not significantly faster; the largest gap was in debugging (Shen2026, read in part).
- In two laboratory trials of learning programming, a language model made no overall difference to unaided learning, but copying answers increased "substitutive but not complementary use" and lowered understanding (Lehmann2025, read in part).
- 69 novice programmers aged 10 to 17 who had a code generator for writing tasks, each followed at once by an unaided modification task, were not worse one week later without it (Kazemitabaar2023, read in part).
- Calculators: across 53 school studies, paper-and-pencil skills tested without calculators were on average not hurt, with some negative subsets (Ellington2000, read in part).

**What it means for Archē.** H20's checker and its "other approaches" must not do the learner's step for them. The protective design held the solutions but gave hints. Bastani's hint arm was built from per-problem, teacher-written content made in advance; our inference is that such content can be authored when a unit is made, which fits P3. Learners' own sense of how much they learned was wrong in both directions (H22).

[controlled studies; school pupils (Turkey, mathematics; novices aged 10–17, programming), other: professional programmers, laboratory learners of programming; meta-analysis of school pupils (calculators); H19, H20, H22, P3; sources: Bastani2025, Shen2026, Lehmann2025, Kazemitabaar2023, Ellington2000]

**Confidence:** medium; every test was within a week, none on proofs.

### J9. Attempt first, then a verdict on the learner's own work with an explanation, taught most; an alternative answer after the attempt taught no more than bare feedback

**Found.**

- In three online experiments on nutrition judgements (Gajos2022, read in part), the condition closest to "attempt, then the system checks" (the learner decides, then gets a verdict on that decision and an explanation) gave the largest learning in all three (0.325, 0.354, 0.320). The condition closest to "attempt, then the system shows another answer" (the learner decides, then sees the machine's recommendation and explanation, without a verdict on their own answer) gave 0.121, no better than bare correctness feedback (0.157), and far worse than verdict with explanation. An explanation shown before deciding, without the answer, also taught (0.342). Tests were immediate.
- In a preregistered study of about 1,200 online adults on mathematics problems, explanations from a language model beat answers alone, most for those who attempted first (Kumar2023, summary only).
- Four chess grandmasters solved puzzles, then saw AlphaZero's line, then solved new puzzles on the same concepts; three of four improved (0 to 42%, 33 to 58%, 25 to 42%, 38 to 44%), with no control group. They "often mention AZ's move … but ultimately did not choose the move" (Schut2023).

**What it means for Archē.** H18's attempt-first order has support beyond mathematics. H20's two halves part ways: checking the learner's own proof and saying why is the form that taught; showing another approach afterwards, by itself, is not shown to widen anything. On Q29, preference survived exposure to a better alternative in grandmasters. Our inference: pair each alternative with a task that requires it, not only a display.

[controlled studies; other: online adult volunteers (nutrition; mathematics, not verified), four chess grandmasters (one group, no control); H18, H20, Q29; sources: Gajos2022, Kumar2023, Schut2023]

**Confidence:** low to medium.

### J10. Beside automation, choosing and monitoring decay while execution holds; experts defer to wrong machine advice

**Found.**

- Sixteen airline pilots with long careers of automated flying kept their hand-flying and instrument scanning "mostly intact", but when asked to do the cognitive work of manual flight, "Only 1 pilot was able to complete the arrival, approach, and missed approach without committing any of the errors described". Errors went with time spent in task-unrelated thought (r = .56) (Casner2014, read in full). An older study, known only from Casner's account, says hand-eye skills need occasional practice and cognitive skills frequent practice. The regulator asks operators to schedule manual flying (FAA2013).
- Experienced endoscopists detected fewer adenomas without the machine (28.4% to 22.4%) during a period when they also used it (Budzyn2025, observational, read in full); a prospective study found no change after the machine was removed (Pedersen2026, read in full).
- Radiologists of every experience level followed wrong machine suggestions: very experienced readers fell from 82.3% to 45.5% correct when the suggestion was wrong (Dratsch2023, abstract only).

**What it means for Archē.** For H23's "prevent un-learning", our inference is that what fades first is choosing and tracking, not executing; review should give unlabelled problems where the learner must choose, with varied instances (pilots who practised a few familiar failures "performed no better"). For H8 and H10, human reviewers shown a machine's verdict will tend to defer to it.

[observation and one controlled study; other: airline pilots, endoscopists, radiologists; expert testimony (regulator); H8, H10, H23; sources: Casner2014, FAA2013, Budzyn2025, Pedersen2026, Dratsch2023]

**Confidence:** low to medium; Dratsch is abstract only.

### J11. In every craft a person opposite the learner does jobs the hypotheses assign to no one

**Found.**

- *Judging readiness from whole work.* The Steps teacher moves a student on by watching their games (ChessSteps).
- *The adversarial oral check, and finding "the gist".* In the Moscow leaflets "the pupil tries to convince the instructor that his/her argument is correct, while the instructor tries to find an error in it", and "the main goal of the instructor is not to find as many formal inaccuracies as possible, but to find out, together with the pupil, the gist of the matter" (MCCME).
- *The next hint, and an individual route.* Instructors give "additional simplifying questions" that "fill in the gaps between the problems", creating "an individual course for each pupil" (MCCME). A circle teacher calls an unmodified sheet "ineffective, since extremely few children can solve it sensibly without additional motivation and explanation" (Kovaldzhi2015).
- *Explanation first, machine second.* The Go teacher reviews games with his own view first (Djepov2018).
- *Resistance and error.* The judo partner makes a throw work or fail (DeCree2026). Machine sparring partners raised ratings most where human partners were scarce, but left players worse at exploiting human errors (Gaessler2023).
- *Stand-ins found:* workbooks with answer keys and scripted lessons (the Steps Method's last step is written "for the independent learner"), puzzle servers, engines as opponent and analyst, recordings of oneself and a co-written practice map in music (AntoniniPhilippe2020, MateosMoreno2024), a visible list of named techniques with a periodic prompt to stop and look at it (Schoenfeld1979), and levels that restrict the tools (Linehan2014).
- *Not found:* any stand-in for the oral check that looks for the gist, or for judging readiness from whole work.

**What it means for Archē.** For the design question on what must stand in for a teacher (#33): in these crafts the checker of correctness is the easiest job to replace and the only one H20 assigns. Judging readiness, giving the next hint and the conversation about the gist have partial stand-ins at best. Two cheap stand-ins have some support: Schoenfeld's list-and-prompt, and authored hints in place of answers (J8). The leaflet tradition also avoids counting solved problems in public (MCCME), which bears on P1.

[expert testimony and observation; one small controlled study; other: Russian specialised-school and circle pupils, club chess players, Go academy students, judo, conservatory students; undergraduates; H19, H20, H22, H24, P1; sources: ChessSteps, MCCME, Kovaldzhi2015, Djepov2018, DeCree2026, Gaessler2023, AntoniniPhilippe2020, MateosMoreno2024, Schoenfeld1979, Linehan2014]

**Confidence:** medium that the person does these jobs; low on what stand-ins achieve.

## 4. The ticket's added questions

| Question | Answer | Where |
|---|---|---|
| Is technique practised before, beside or after whole pieces in each craft, and does that change with expertise? | Beside in every craft; before at first meeting in chess, judo and one music method; after (extracted from a piece) in music. Testimony says analysis of one's own whole work grows with strength and dialogue gives way to sheets; nothing measured. | J1 |
| Does puzzle-game design (introduce alone, then combine) match problem-sheet sequences? | In shape yes (easy restart, rising peaks, failure cases); in unit no (mechanic against topic and theorem); combination is a stated aim only in games. Neither is tested on learning. | J5 |
| What does the person opposite the learner do, and what stands in? | Judges readiness, checks adversarially for the gist, gives the next hint, explains, resists and errs. Stand-ins exist for checking, sparring and staging; none for the gist. | J11 |

## 5. The case study's questions for field J

| Question | Verdict | Answer and evidence |
|---|---|---|
| **Q18** (blocks the design): which moves get a technique unit? | Answers in part | No craft gives every move a unit, and none leaves it to the learner alone. An editor drafts a small core, names a tail of moves once distinct and in use, gives many moves a name and drill and some a page, and leaves many unnamed (J2). Broad labels did not transfer (Schoenfeld1979). A test for admission (teachable from instances to unseen instances) exists for machine-found concepts (Schut2023). The crafts suggest option (b) or (c) with tiers, not (a). |
| Q19: is a technique a kind apart, and authored or computed? | Answers in part | Both forms exist: computed pages over rule-tagged instances (Lichess), authored lessons with a search strategy (ChessSteps), cue-and-action rules (Schoenfeld1979), a statement used as method (the induction leaflet, MCCME) (J3). No comparison on learning. |
| Q22: what sits above a technique? | Answers in part | Families by purpose (Go tesuji; judo groups; Lichess categories), cue checklists ("net? ladder?"; Schoenfeld's integer parameter), and "strategy" above "tactics" in circle teaching (Kovaldzhi2015). Choosing among siblings is trained on unlabelled mixed sets (J4). |
| Q23: is choosing what to apply a technique to part of it, and how is it recorded? | Answers in part | Crafts treat choosing as a separate ability: sport measures decision making apart from execution; Schoenfeld separates "how" from "when"; the Steps Method tests it on mixed workbooks and in games (J4). None records it per technique. |
| Q29: what counts as leaning on a technique, and when to push? | Bears weakly | Preference survived exposure to a better alternative (Schut2023). Leaning on a machine is the clearer case: learners chose substitution when allowed, and withholding answers removed the harm (J8). No source gives a rule for when to push. |
| Q67: repetition, variation, non-instances, spacing | Answers in part | Crafts repeat a subject with new instances, then return to it at a higher level (ChessSteps); bianshi varies one thing at a time (J6). In motor learning a moderate schedule beat both extremes in one small study (Landin1997), and pooled benefits of interleaving shrink to nothing in applied settings (Czyz2024a, Czyz2024b). Non-instances come after introduction, as failure cases. No numbers carry to proofs. |
| Q68: how to spend a finite supply of unseen instances | Answers in part | Crafts keep separate pools: labelled for teaching, unlabelled mixed for testing choice, whole performances as the final test (ChessSteps). Instances shown with the answer first are lost for learning (J9). Chess and games generate instances freely; mathematics may not. |
| Q88: does a valid proof by another route say anything about not selecting a technique? | Bears weakly | Scoring against one canonical answer misread strong alternatives (Schut2023); a solved puzzle did not show the intended mechanic was understood (Scozzi2017). Neither settles what another route says. |
| Q161: order among techniques | Answers in part | Editor-drafted in chess and judo (judo's by the partner's safety, not by prerequisites); absent in Lichess and Go tesuji; computed in Butler2015, where it needed editor weights and stalled (J3). |
| Q162: what a technique entry holds | Answers in part | Recurring fields: name, cue or search strategy, the move, demonstration, instances across contexts, failures and wrong uses, near neighbours, and a summary (ChessSteps, GoSensei, Schoenfeld1979, MCCME). Entries vary in richness within one catalogue, which suggests optional fields over a fixed full schema (our inference). |

## 6. Verdicts on the hypotheses touched

| Hypothesis | Verdict from this field | Findings |
|---|---|---|
| H1 (knowing a result apart from near neighbours) | Supported for techniques, through failures and near neighbours | J6 |
| H3 | Sharpened: techniques ranked below theorems fits the problem-sheet tradition; "every exercise shows where else" must act after the attempt; a facet of unprompted call-up is missing; no craft gives every move a unit | J1, J2, J4, J5 |
| H4 | Silent on the four kinds; supports failures and non-instances as material attached to a technique | J2, J6 |
| H8 | Machine-found concepts can be taught to experts; human reviewers defer to machine verdicts | J7, J9, J10 |
| H10 | Review shown a machine verdict is biased toward it | J10 |
| H16 | Computed orders need editor weights | J3 |
| H17, H22 | Progress on a technique is judged in whole work; completion does not show understanding; learners misjudge their own learning beside a machine | J1, J5, J8 |
| H18 | Supported in its "some theorems, recommended" form; attempt-first supported | J5, J9 |
| H19, H24 | The person opposite does jobs no hypothesis assigns | J11 |
| H20 | "Checks it" supported in the form verdict plus explanation; "shows other approaches" not shown to teach by itself; "widens repertoire" untested | J8, J9 |
| H23 | Un-learning beside a machine hits choosing and monitoring first | J10 |
| P1 | The problem-sheet tradition avoids public counts | J11 |
| P3 | Tension with H20: the Go gains came through analysis of each new game; protective hint content can be authored in advance | J7, J8 |

## 7. What was left out, and proposed follow-ups

*To be completed.*

## 8. Objections and answers

*The attack has not run yet.*

## 9. Sources and how they were read

*To be completed after the deep read.*

## 10. How this report was made

*To be completed.*
