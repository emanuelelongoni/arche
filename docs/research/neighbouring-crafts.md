<!-- STATE
Milestone: draft with the deep read folded in (30 November 2026, about 23:55 UTC). Session started about 22:20 UTC.
Done: plan; sweep workflow wf_78c91f82-742 (4 agents); deep-read workflow wf_9f11fd75-d35 (3 agents: D1 chess and Go, D2 machines and proof checkers, D3 labels, problem sheets, music). Main session read Linehan 2014 in full and spot-checked nine figures.
Running: attack workflow wf_e681a310-80e (4 fresh agents: A1 J1-J3, A2 J4-J6, A3 J7-J10 and J12, A4 cross-cutting), launched about 23:32 UTC.
Next: answer every objection in section 8 and correct the body; re-check that corrections appear; rewrite the summary; final commit.
Scratch notes and source texts live in the session scratchpad only. A fresh session cannot reuse them; it should take this file as the record and rerun only the attack.
Ledger: agent runs 11 (4 sweep, 3 deep read, 4 attack; at most 4 at once); about 1.79M subagent tokens; web searches 1 main + about 50 sweep + about 25 deep read; no search refused; many fetches blocked (section 9.2).
-->

# Field J report

Neighbouring crafts that train technique apart from repertoire, or train people beside stronger machines, surveyed for Archē. Ticket #23, first research wave, round one. Written on 30 November 2026 by an unattended session. **Draft: not yet attacked.**

**How to read it.** Section 1 is for the owner. Section 2 gives the labels. Section 3 gives the findings, each with its grade. Section 4 answers the three questions the ticket added. Section 5 answers the case study's ten questions for field J. Section 6 gives the verdict on each hypothesis touched. Section 7 says what was left out and proposes follow-ups. Section 8 records the attack and the answers. Section 9 lists every source and how it was read. Section 10 says how the report was made.

## 1. Summary for the owner

*To be rewritten after the attack.*

**What was done.** Seven agents met about 80 sources on chess and Go; music, sport and judo; workers and learners beside stronger machines; puzzle-game design; and Russian problem sheets. Most sources that carry a finding were downloaded and read in full or in part. No source studied the fixed audience, and almost none used proofs.

**Findings, what each means, and confidence.**

1. *Technique is practised beside whole performances in every craft found; progress is judged in whole work; in chess, reviewing one's own games went with faster gains than puzzles, which were no better than playing* (J1; H3, H17, H22). Credit a technique from its unprompted use in the learner's own proofs, and make review of one's own work central. Medium; the chess data are observational.
2. *Crafts name a small, drafted set of techniques, give many moves a name and a drill and few a page, and leave many moves unnamed* (J2; Q18; H3, H4). No craft gives every move a unit. Medium for the pattern; low for proofs.
3. *A technique's page can be computed from tagged instances; computed orders needed an editor* (J3; Q19, Q161). Low to medium.
4. *Crafts teach with the technique's name and test choice without it* (J4; H3, H18, H20, H22). Naming steps in worked examples helped transfer; naming the technique on a problem gives the answer away. H3's "where else" should come after the attempt, and H3 lacks a facet for calling a technique up unprompted. Medium.
5. *The puzzle-game order (introduce alone, practise, combine, escalate) is documented, never tested on learning; problem sheets share its shape but are organised by topic and theorem* (J5; H3, H18). Medium.
6. *Crafts teach a technique through its failures and its near neighbours; varying instances helped only after preparation* (J6; H1, H3). Low to medium.
7. *Beside superhuman engines, professional Go play improved sharply, and Korean players cut off by military service did not improve; chess gains were modest* (J7; H8, H20, P3). Medium; mechanism unobserved.
8. *A machine that hands out answers during practice lowered unaided skill; one that withheld answers did not; learners did not notice* (J8; H19, H20, H22, P3). Medium; tests within a week.
9. *Attempt first, then a verdict on one's own work with an explanation, taught most; an alternative shown after the attempt taught no more than bare feedback* (J9; H18, H20, Q29). Low to medium.
10. *Beside automation, choosing and monitoring decayed while execution held; experts deferred to wrong machine advice* (J10; H8, H10, H23). Low to medium.
11. *In every craft a person opposite the learner does jobs no hypothesis assigns: judging readiness from whole work, the adversarial oral check, the next hint* (J11; H19, H20, H22, H24). Medium.
12. *Students who learned proof with a proof assistant showed, at most, small and confounded gains on paper; in one course pen-and-paper proofs were worse, blamed on a scaffold never withdrawn* (J12; H20). Low.

**What stays unknown.** Any controlled test of technique drill against whole performance in a craft; any test of the puzzle-game order on learning; anything beside a machine beyond a week; anything about adults who study for years for its own sake.

**Ideas not considered before.** A facet of unprompted call-up in H3. Review of one's own finished proofs as the core practice. A teachability test for admitting a technique unit. "Find the mistake" items in every technique. Problems held back unlabelled to measure choice. Withdrawing the checker's running display of goals as a learner advances.

## 2. Labels and grading

- **H1–H27** are the hypotheses of the vision statement. **P1–P9** are its nine unruled proposals, numbered as in the case study (its section 1.2): P1 no points or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made, not when a learner acts; P4 three content states; P5 a unit is one thing of one kind, with explanations, examples and exercises attached and the lesson computed; P6 every connection carries a checkable reason; P7 estimated hours stay out of the daily view; P8 alternative formal proofs in Archē's own Lean project; P9 gaps on routes set the build order.
- **J1–J12** are this report's findings. **Q18, Q19, …** are the case study's questions (its section 5).
- **Technique, repertoire, drill.** Here a *technique* is a named, reusable move (a chess fork, a judo throw, a proof by induction). *Repertoire* is the stock of whole pieces a practitioner can perform (games, pieces of music, bouts, proofs of theorems). A *drill* practises a technique apart from a whole piece.
- **Kind of evidence:** controlled study (an experiment with a comparison group; "meta-analysis" when many are pooled); observation (no manipulation, including archives, natural experiments and analysis of games, code or course materials); expert testimony (a practitioner's or designer's account, a narrative review, a method's own literature); our own inference.
- **Who was studied:** school pupils, undergraduates, mathematicians, or "other:" with the exact population. No source studied the fixed audience: adults who study proof-based mathematics for years for its own sake. Every step from a craft to proving is our own inference, even where not marked.
- **How a source was read** (section 9): read in full; read in part (which parts); abstract only; search snippet only; summary only (fetch tool: a model's account of a page, not the page); known only from another source's account; recalled, not opened. "Read" means an agent downloaded the file and read the extracted text. No label was raised after the fact.
- **Numbers.** *d* or *SMD* is a difference between groups in standard deviations: about 0.2 is small, 0.5 medium, 0.8 large. *r* is a correlation from −1 to 1. *β* is a regression coefficient. *ES* is an effect size as the source reports it. *p* is the probability of a result at least as extreme if there were no effect.

## 3. Findings

### J1. Technique is practised beside whole performances, and progress is judged in whole work

**Found.**

- *Chess, observed at scale.* A study followed 44,213 new Chess.com accounts for six months (Southwick2026; article abstract only; the authors' open data, code and output read in part). Players spent 90.4% of their time playing games, 4.6% requesting reviews of their own games, 4.0% on tactics puzzles and 1.0% on video lessons. Per estimated hour, rating gains over time were larger for reviews (coefficient 4.42) and lessons (5.21) than for games (0.79); puzzles (0.73) did not differ from games (p = .67). The authors: "both lessons and reviews significantly outperformed gameplay … whereas puzzles did not". Players who started stronger spent more time on reviews (14.3% at a starting rating of 2,000 or more against 3.8% below 200) and on puzzles (7.6% against 2.9%). Limits: players chose their own activities; hours were estimated from counts; the lessons figure falls to about the games figure if lessons are counted at their full length (our arithmetic from the authors' own measurement); the comparison across rating bands was not preregistered. The abstract's "3.61× advantage" pools reviews, lessons and puzzles and is a ratio of two interaction terms.
- *Chess, retrospective.* Among tournament players, hours of solitary serious study were the strongest predictor of rating; grandmasters reported about 5,000 hours in their first decade, about five times intermediate players (Charness2005, abstract only). Study and tournament hours loaded on one factor, so they could not be separated; tournament play added almost nothing once study was counted (Burgoyne2019, read in part). What "serious study" contained is not reported in what was read.
- *Chess, a course.* The Steps Method, a six-step Dutch course for club players, teaches one tactical subject per lesson with workbook pages of twelve puzzles, beside playing games. A student moves on when the lessons show in their own games: "When a student only solves chess puzzles, but never plays games, he/she won't be able to implement the learned knowledge into their games"; "the stronger a player becomes the more effective it is to analyze his/her games" (ChessSteps).
- *Go.* At a Beijing professional-track academy a participant's day held a rapid game, two league games, two problem tests and a review session (Djepov2018).
- *Judo.* In 1895, and again in 1920, the Kōdōkan took single throws out of the pre-arranged forms (kata) into a graded list (the gokyō), because starting "with a single throw that is broken up into pieces" taught better and kata alone "are not sufficient for real randori" (free sparring). Throws are drilled singly and used freely in randori (DeCree2026).
- *Music.* Seventeen advanced piano students practised a three-bar passage as long as they liked and played it the next day. Practice time (r = .18), number of trials and number of correct trials did not predict next-day quality; the *proportion* of correct complete trials did (r = −.71, negative meaning better). The best three located each error precisely, varied tempo and repeated a spot "until … stabilized" (Duke2009, read in full). Six artist-level trumpet players isolated portions as small as two notes and reinserted them, and "expressive elements were present in every performance trial" (KillionDuke2025). A concert pianist attended to structure, then technique, then interpretation, then expression; a cellist did the reverse (Chaffin2004, Chaffin2009).
- *Sport.* The traditional order is "isolated drills before applying them into game-based settings". In a meta-analysis of 7 small studies, game-first teaching improved in-game decision making (ES 0.89, 95% CI 0.12 to 1.65) without a significant difference in execution; evidence graded low (AbadRobles2020, summary only; Breed2024, read in part).
- *Mathematics problem sheets.* In the Moscow "leaflet" system the whole piece is a theorem whose proof the pupil assembles; techniques are rarely practised apart (MCCME, Davidovich2008).

**Before, beside or after, and expertise.** Beside is universal here. Before occurs at first meeting (one subject per lesson in chess; single throws in judo; a piece's "ingredients" before the whole in one music method, MateosMoreno2024). After occurs in music, where a hard spot is cut out of a piece being learned. With expertise, the one measured allocation shows stronger players spending more on reviewing their own games and on puzzles (Southwick2026); testimony says analysing one's own games pays more with strength (ChessSteps) and professionals locate technique more finely inside pieces (Chaffin2009).

**What it means for Archē.** The crafts judge a technique by its use in whole work, and the activity most like isolated technique drill (puzzles) went with no faster gain than plain play, while review of one's own whole games went with the fastest. Our inference: the nearest analogue of "own games" is the learner's own proofs. A profile should credit a technique from its unprompted use there, not from technique exercises alone (H22, H17), and review of the learner's own finished proofs, with feedback, deserves a central place in practice (H20).

[observation (archival, large; retrospective); expert testimony; one correlational study; other: new online chess players, tournament chess players, club chess players, strong amateur Go players, judo (historical), advanced piano students, professional musicians, school and university physical-education pupils, Russian specialised-school pupils; H3, H17, H20, H22; sources: Southwick2026, Charness2005, Burgoyne2019, ChessSteps, Djepov2018, DeCree2026, Duke2009, KillionDuke2025, Chaffin2004, Chaffin2009, MateosMoreno2024, AbadRobles2020, Breed2024, MCCME, Davidovich2008]

**Confidence:** medium that "beside" is the norm and that whole work is the test; low to medium on puzzles against reviews (one observational study).

### J2. Crafts name a small, drafted set of techniques, give many moves a name and a drill and few a page, and leave many moves unnamed

**Found.**

- *Judo.* The teaching core was drafted by people: 42 throws in 1895, revised to 40 in 1920 by a committee of six senior students (eight dropped, six added), ordered by ease of falling for the partner, ease of application and low risk. Throws outside the core were admitted later by "naming" them: 17 "newly named techniques" in 1982, 2 in 1997 and 1 in 2017, for 68 recognised throws, "mostly variations on existing techniques". The later categories have no teaching order: "It does not seem that pedagogical motives significantly infused the choice … nor how they are ordered". A scholar proposes 25 more (DeCree2026). Named principles such as unbalancing (kuzushi) and distance (ma-ai) get no list entry and are taught through kata. One throw family made 14.8% of scored throws at the 2012 Olympics (Sterkowicz2013).
- *Chess.* Lichess, the largest open puzzle library, lists 25 tactical motifs (14 "motifs" and 11 "advanced") and 19 named mate patterns. Every theme gets a practice set and a one-line description; 21 themes have a linked study chapter, 17 of them among the 25 motifs (Lichess, code read in part). The Steps Method's second step has 13 single-subject lessons and 9 more in a supplementary book (ChessSteps).
- *Go.* The community's tesuji index lists about 25 to 30 named tactical moves grouped by purpose, beside pages titled "Nameless tesuji" (GoSensei).
- *Mathematics.* A circle book gives a few elementary techniques chapters of their own (parity, pigeonhole, invariants, induction) beside topic chapters (Fomin1996, contents only); Engel's problem book has five strategy chapters and eight topic chapters (Engel1998, contents only). At School 57, induction is the one technique-named mandatory leaflet (Davidovich2008, Dorichenko1997). In a seven-student experiment the heuristic "subgoals" did not transfer: "merely a convenient label for a whole class of related but different skills" (Schoenfeld1979).
- *Machines.* Concepts found inside AlphaZero were kept for teaching only if a naive student network trained on a concept's example positions improved on unseen ones, and if the concept was new (Schut2023). That is a test for admitting a unit, applied to networks, not people.

**What it means for Archē.** On Q18, no craft gives every move a unit, and none leaves the choice to the learner alone. The pattern is an editor-drafted core; a named tail admitted when a move is distinct and in use; a name and drill for many moves and a full page for some; many moves left unnamed. Schoenfeld's failure suggests that a unit must be narrow enough to have a recognisable cue. Our inference: admit a technique unit on stated tests (a recognisable cue; reach across areas; perhaps teachability from instances), with a lighter tier of named tags below it.

[observation of documents and code; expert testimony; one controlled study of 7 undergraduates; other: judo syllabus (historical), Olympic judo athletes, Lichess puzzle library, Go reference community, chess course, Russian specialised-school pupils; H3, H4, P5; sources: DeCree2026, Sterkowicz2013, Lichess, ChessSteps, GoSensei, Fomin1996, Engel1998, Davidovich2008, Dorichenko1997, Schoenfeld1979, Schut2023]

**Confidence:** medium for the counts as of 30 November 2026; low for carrying the pattern to proofs.

### J3. A technique's page can be computed from tagged instances; computed orders needed an editor

**Found.**

- Lichess tags puzzles by rules in code: a fork, for example, is a move of the solver's piece that attacks more than one more valuable or undefended non-pawn piece. Of 58 declared tag kinds, rules assign 54. Most theme pages are the filtered set plus one line of text (Lichess). Where every tag on the site comes from, and how accurate the tags are, is not established.
- In a mathematics puzzle game, concepts were computed as short sequences of solution features, combinations as longer ones, and a partial order from inclusion chose the next problem (Butler2015, read in part). The computed progression "takes much smaller steps" than the designer's and, when new concepts ran out, chose "very similar levels over and over"; designers re-weighted it. Engagement did not differ over 2,377 web players, and the authors "cannot be sure the progression had any effect on player engagement at all". Learning was not measured.
- The other pole: the Steps Method writes each lesson by hand, with a goal, prior knowledge, demonstration, exercises and a "search strategy" (ChessSteps). Schoenfeld's heuristics were written as cue and action: "When we see an integer parameter, we should calculate the values and see what happens" (Schoenfeld1979).

**What it means for Archē.** On Q19, both forms exist: computed pages for drill sets over many instances, authored pages for teaching. Rule tagging is done once, when an item is made, which fits P3. On Q161, a computed order alone took tiny steps and stalled; an editor shaped it. No source compares the two forms on learning.

[observation of code and documents; controlled study with an engagement outcome only; other: Lichess puzzle library, web players of a mathematics puzzle game; undergraduates (Schoenfeld); H4, H16, P3, P5; sources: Lichess, Butler2015, ChessSteps, Schoenfeld1979]

**Confidence:** low to medium.

### J4. Crafts teach with the technique's name and test choice without it

**Found.**

- *Naming helps teaching.* In randomised experiments with 90 to 180 undergraduates each, marking and labelling a group of steps in worked examples improved solving of novel problems that needed those steps done differently (Catrambone1998, read in part). A meaningless label ("Ω") did as well as a meaningful one for students with a stronger background and held up better after a week; a label tied to the surface of the example hurt when the roles in the problem were reversed. In introductory programming, given labels beat no labels when practice problems differed from the examples (d = .59), and labels the learners wrote themselves worked as well only when practice was close to the examples (Morrison2020, read in part; Margulieux2012).
- *Naming before the attempt gives the answer away.* Chess: "Solving a chess problem with a subject is significantly easier than a problem without"; the Steps Method's mixed workbooks are "one big test to see if a student can implement the learned knowledge when no subject is given" (ChessSteps). Lichess offers single-theme sets and a "Healthy mix … Just like in real games" (Lichess). Russian circles: "a thematic sheet is in itself a strong hint" (I. S. Rubanov, quoted in Kovaldzhi2015, our translation). Interleaving research: "blocked practice allows students to infer the relevant concept or strategy needed to solve a problem before they even read the problem" (RohrerHartwig2023, read in full; they allow some blocked practice at first meeting). Go: "playing joseki is easy [but] choosing the right one is hard" (GoWiki).
- *Knowing is not choosing.* In Schoenfeld's study (7 undergraduates), named heuristics with cue overlays, practised in blocks, beat the same problems scrambled and unnamed: all four treated students outscored all three controls. Controls did not discover the techniques. But "the fact that a student knows how to use a strategy is no guarantee whatsoever that the student will indeed use it", and several posttest problems would "have gone unsolved" without a timed prompt to look at the list (Schoenfeld1979, read in full). The design confounds naming, cue overlay, blocking and a prompt at test.
- Sport separates "technical skill (isolated skill tests)", "skill execution (in-game)" and "decision making", and teaching moves them differently (Breed2024, AbadRobles2020).

**What it means for Archē.** H3 says every proof and exercise shows where else its techniques appear. In a worked proof or an explanation, a name on a group of steps helped transfer; on a problem before the attempt, it gives away the choice. The crafts show the name in teaching and after the attempt, and keep unlabelled mixed sets to test choice. H3's three ways of understanding (fluency; what it uses and illuminates; knowing it apart from neighbours) do not include *calling the technique up unprompted*, which Schoenfeld found separate from knowing it. Our inference: add that facet, measure it on unlabelled items, record it apart from execution (Q23), and tie a technique's name to its structure, not to the surface of one example.

[controlled studies; undergraduates; expert testimony and controlled studies reported in a review; school pupils; other: club chess players, Go players, Russian circle pupils, physical-education pupils; H3, H18, H20, H22; sources: Catrambone1998, Morrison2020, Margulieux2012, ChessSteps, Lichess, Kovaldzhi2015, RohrerHartwig2023, GoWiki, Schoenfeld1979, Breed2024, AbadRobles2020]

**Confidence:** medium that a name on a problem gives the technique away and that a name in worked examples helps near transfer; low on the size of either for proofs.

### J5. The puzzle-game order is documented, never tested on learning; problem sheets share its shape but are organised by topic and theorem

**Found.**

- Linehan and others analysed play-through videos of Portal, Portal 2 (co-operative mode), Braid and Lemmings. One researcher counted, for each puzzle, the minimum number of actions and whether each was new (Linehan2014, read in full). In the first three games, "each of the main skills are introduced separately … through a simple puzzle that requires little more than the basic performance of the new skill"; then puzzles mix it "with previously learned skills", and complexity rises "until the point at which the next new skill is introduced". Lemmings differs: most of its eight skills appear in the first seven levels and are practised much later, and early levels restrict the player to one or two skills "so that the player is forced to solve the puzzle with that specific skill". The authors say whether this order is best "is an empirical question". No learning was measured.
- The follow-up watched 14 adults play Portal for 40 minutes. Some finished a level "accidentally" ("I don't know how I did it"), and a misunderstanding from an early level resurfaced later, despite a design meant to force the right move (Scozzi2017, read in full).
- Two targeted searches found no study that tests this order against another on learning or transfer. A randomised study of difficulty order on Rubik's cubes found nothing (d = 0.11, 133 adults, 12 minutes; Daniels2022), and fixed against free order of mini-games in a learning game made no difference to learning (Wang2019, reporting earlier work).
- Moscow leaflets share the shape: each "begins with sufficiently simple problems" and rises to "difficulty peaks … one in the middle and the other at the end"; "each subsequent leaflet begins with easy problems", so the staircase "never reaches the really difficult things, no matter how many leaflets are covered" (MCCME). At School 57, mandatory leaflets are handed in in order, a leaflet must be closed before the next is accepted, and "sometimes it is prescribed to use a particular method" (Davidovich2008). Return to earlier leaflets happens in the conversation with the teacher, not on the sheets.
- The unit differs. A game introduces a *mechanic*. A leaflet introduces a *topic leading to a theorem*: "an outline of sorts for a mathematical paper of the definition-theorem-proof kind, in which the pupil is asked to fill in the missing proofs" (MCCME). Combining a new technique with earlier ones is the game designer's stated aim; it is not stated for the sheets.
- Designers add a twist: Nintendo's four-panel structure (introduce, develop, a "change-up", conclude; Hayashida2012) and Jonathan Blow's late puzzle in which an established exemption no longer holds (Blow2011).

**What it means for Archē.** Answering the ticket: the puzzle-game pattern matches problem sheets in shape (easy restart, rising peaks), not in unit. Sheets organise by theorem and topic and give a technique its own unit only for a few elementary methods, which fits H3's ranking of techniques below theorems. For H18, the leaflet system is H18 done fully, and its authors say it takes much time and cannot alone supply enough knowledge for serious mathematics; books and lectures follow. That supports H18's "some theorems, recommended". Scozzi's finding means a checked solution shows that a proof works, not which technique the learner grasped (H20, H22).

[observation of games and course materials; expert testimony; two small or null controlled studies; other: four commercial games, 14 adult regular gamers, 133 university-community adults, middle-school pupils, Russian specialised-school pupils; H3, H14, H16, H18, H20, H22; sources: Linehan2014, Scozzi2017, Daniels2022, Wang2019, MCCME, Davidovich2008, Hayashida2012, Blow2011]

**Confidence:** medium that no test of the order exists (two searches); medium for the comparison of shape.

### J6. Crafts teach a technique through its failures and its near neighbours; varying instances helped only after preparation

**Found.** The induction leaflet asks the pupil to "Find a mistake" in three wrong inductions, tests well-ordering on the integers, and ends with strong induction as a sibling (MCCME; the same structure in Dorichenko1997). Blow tests each rule "with everything in your world" and ends a world with the one case where the regularity fails (Blow2011). Go keeps pages on wrong moves (anti-suji) and on how a tesuji differs from its neighbours (GoSensei). Chinese "teaching with variation" (bianshi) uses three kinds of problem set: one problem with one condition varied, one problem solved several ways, and several problems solved one way; the rule is to vary what is not essential and hold what is, a few things at a time (Jacques2018, LaiMurray). Its outcome evidence is an uncontrolled rise in pass rates in one district (known only from Jacques2018). In a randomised study of 215 undergraduates, varied examples beat similar ones only after verbal preparation on the structure; without it there was no advantage (BraithwaiteGoldstone, read in full).

**What it means for Archē.** H1 asks a learner to know a result apart from its near neighbours; the crafts do this for techniques with wrong uses and the case where the technique fails. The three bianshi sets map onto H3's "where else" (several problems, one method), H20's "other approaches" (one problem, several methods) and near neighbours (one condition varied). On Q162, an entry should hold failures and non-instances. On Q67, variety helps once the structure has been pointed out, not before.

[expert testimony; observation of materials; one controlled study of undergraduates; other: Russian specialised-school pupils, game designers, Go players; school pupils (bianshi); H1, H3, H4; sources: MCCME, Dorichenko1997, Blow2011, GoSensei, Jacques2018, LaiMurray, BraithwaiteGoldstone]

**Confidence:** low to medium.

### J7. Beside superhuman engines, professional Go play improved sharply, and players cut off from the engines did not; chess gains were modest

**Found.**

- Decision quality of professional Go players, scored by an engine over 5.8 million moves, was flat for 66 years and rose after superhuman programs appeared in 2016–17. Novel moves, worse than average before (β = −0.608), became relatively better after (interaction β = 0.515). About 40% of human moves matched the engine; the other 60% also improved, and gains appeared after move 21, where 99% of positions are new, so memorising engine openings does not explain them all (Shin2023, read in full).
- Korean professionals doing military service, without access to the programs, were compared with those who had access: after open-source engines that show win probabilities and variations appeared in October 2017, the gap to the engine narrowed by 0.278 percentage points more in the access group (p < .01, moves 1–50 only); after AlphaGo's games alone, there was no significant difference; a placebo test before AlphaGo found none (Shin2021, read in full). The size of the military group is not reported, and those serving also lost play and study time.
- A study of 749,190 moves found a 30.5% improvement over the first 30 moves after a public superhuman program in 2017, larger for younger and weaker players (Choi2025, read in part). A player said peer review of games "became almost meaningless" once the engine gave win probabilities.
- Chess: regional access to chess computers from 1970 to 2000 went with an annual rating about 11 points higher, only for players weaker than the machine of the day, and most where human partners were scarce; machine-trained players were worse at exploiting human blunders (Gaessler2023, working paper read in part). Among elite players, neural-network engines had no significant effect on the best (Bilalic2026, read in part).
- In all these, how players used the engine was not observed. In the Go academy the teacher "shows first what he is thinking about and then afterwards he checks if AI agrees" (Djepov2018). A strong amateur warns that the engine "can lead you to misunderstand many many things, especially if you are not even a dan player yet".

**What it means for Archē.** Learning beside a stronger machine carried over to unaided play in Go, and the Korean comparison ties the gain to access. The authors read the timing as showing that the engine's evaluations, not its bare moves, taught; the design does not isolate that. Our inference for P3: the gains came through engines analysing positions the players chose, at the time of study, which is machine work at use, not at authoring. H20's checker is the same kind of work. P3 and H20 conflict unless the check is cheap.

[observation (archival; natural experiments); expert testimony; other: professional Go players 1950–2021, Korean professional Go players 2014–2020, rated chess players 1970–2000, elite chess players 1985–2021, Go academy students; H8, H20, P3; sources: Shin2023, Shin2021, Choi2025, Gaessler2023, Bilalic2026, Djepov2018]

**Confidence:** medium that Go play improved with engine access; low on why.

### J8. A machine that hands out answers during practice lowered unaided skill; one that withheld answers did not; learners did not notice

**Found.**

- In a preregistered randomised trial with about 1,000 Turkish high-school pupils in four 90-minute sessions, a chat assistant that gave answers raised practice scores by 48% and lowered scores on the closed-book exam that followed by 17% of the control mean (−0.054 against 0.321). A version given the teacher's solutions and told to give hints, not answers, raised practice scores by 127% and left the exam unchanged (−0.004, not significant). Pupils in neither arm perceived the difference; the hint arm thought it had done better (Bastani2025, read in full).
- 52 professional programmers learning a new library with an assistant that could write the code scored 15.4% lower on a quiz without it (d = 0.738) and were not significantly faster; the largest gap was in debugging (Shen2026, read in part).
- In laboratory trials of learning programming, a language model made no overall difference to unaided learning, but allowing copy and paste increased "substitutive but not complementary use" (Lehmann2025, read in part).
- 69 novice programmers aged 10 to 17 who had a code generator for writing tasks, each followed at once by an unaided modification task, were not worse one week later without it (Kazemitabaar2023, read in part).
- Calculators: across 53 school studies, paper-and-pencil skills tested without calculators were on average not hurt, with some negative subsets (Ellington2000, read in part).

**What it means for Archē.** H20's checker and its "other approaches" must not do the learner's step for them. The protective design held the solutions but gave hints, and it was built from per-problem content written in advance; our inference is that such content can be authored when a unit is made, which fits P3. Learners' sense of how much they learned was wrong in both directions (H22).

[controlled studies; school pupils (mathematics, Turkey; programming novices aged 10–17); other: professional programmers, laboratory learners of programming; meta-analysis of school pupils (calculators); H19, H20, H22, P3; sources: Bastani2025, Shen2026, Lehmann2025, Kazemitabaar2023, Ellington2000]

**Confidence:** medium; every test came within a week; none used proofs.

### J9. Attempt first, then a verdict on one's own work with an explanation, taught most; an alternative shown after the attempt taught no more than bare feedback

**Found.**

- In three online experiments on nutrition judgements (Gajos2022, read in part), the condition closest to "attempt, then the system checks" (decide, then get a verdict on that decision and an explanation) gave the largest learning in all three (0.325, 0.354, 0.320). The condition closest to "attempt, then the system shows another answer" (decide, then see the machine's recommendation and explanation, without a verdict on one's own answer) gave 0.121, no better than bare correctness feedback (0.157). An explanation shown before deciding, without the answer, also taught (0.342). Tests were immediate.
- In a related study by the same group, making people decide first, or wait, before seeing a machine's answer reduced their deference to it when it was wrong; there was no learning measure, and the three ways of forcing were not distinguishable (Bucinca2021, read in part).
- In a preregistered study of 1,200 participants on mathematics problems, explanations written by a language model beat answers alone; "the benefits were largest for those who attempted problems on their own first", "but surprisingly this trend held even for" those who saw the explanation first (Kumar2023, abstract only; population and delay not stated).
- Four former and current world champions solved chess puzzles, then saw AlphaZero's line, then solved new puzzles on the same concepts; all four improved (from 0/12 to 5/12, 4/12 to 7/12, 3/12 to 5/12, and 6/16 to 7/15), with no control group (Schut2023; the journal version read in part). The authors call it "a proof of concept" and name priming as a possible cause. In the preprint, the players "often mention AZ's move … but ultimately did not choose the move".

**What it means for Archē.** H18's attempt-first order has support beyond mathematics. H20's two halves part: checking the learner's own work and saying why is the form that taught; showing another approach afterwards, alone, is not shown to widen anything. On Q29, preference survived exposure to a better alternative. Our inference: pair each alternative with a task that needs it.

[controlled studies; one-group observation; other: online adult volunteers (nutrition), US crowd workers (nutrition), participants of unstated population (mathematics), four chess world champions; H18, H20, Q29; sources: Gajos2022, Bucinca2021, Kumar2023, Schut2023]

**Confidence:** low to medium.

### J10. Beside automation, choosing and monitoring decayed while execution held; experts deferred to wrong machine advice

**Found.**

- Sixteen airline pilots with long careers of automated flying kept hand-flying and instrument scanning "mostly intact", but when asked to do the cognitive work of manual flight, "Only 1 pilot was able to complete the arrival, approach, and missed approach without committing any of the errors described". Errors went with task-unrelated thought (r = .56). Pilots who had practised a few familiar failures "performed no better" on new ones (Casner2014, read in full). The regulator asks operators to schedule manual flying (FAA2013).
- Experienced endoscopists detected fewer adenomas without the machine (28.4% to 22.4%) during a period when they also used it (Budzyn2025, observational, read in full); a prospective study found no change after the machine was removed (Pedersen2026, read in full).
- Radiologists of every experience level followed wrong machine suggestions: very experienced readers fell from 82.3% to 45.5% correct when the suggestion was wrong, after ten training cases in which it was always right (Dratsch2023, abstract only).

**What it means for Archē.** For H23's "prevent un-learning", our inference is that choosing and tracking fade before executing, so review should give unlabelled problems where the learner must choose, with varied instances. For H8 and H10, human reviewers shown a machine's verdict will tend to defer to it.

[observation; one controlled study; expert testimony (regulator); other: airline pilots, endoscopists, radiologists; H8, H10, H23; sources: Casner2014, FAA2013, Budzyn2025, Pedersen2026, Dratsch2023]

**Confidence:** low to medium; Dratsch is abstract only.

### J11. In every craft a person opposite the learner does jobs no hypothesis assigns

**Found.**

- *Judging readiness from whole work.* The Steps teacher moves a student on by watching their games (ChessSteps). At School 57 a new leaflet comes when "the previous assignment had been nearly completed by almost all pupils" (Davidovich2008).
- *The adversarial oral check, and finding "the gist".* "The pupil tries to convince the instructor that his/her argument is correct, while the instructor tries to find an error in it"; "the main goal of the instructor is not to find as many formal inaccuracies as possible, but to find out, together with the pupil, the gist of the matter" (MCCME).
- *The next hint, and an individual route.* Instructors give "additional simplifying questions" that "fill in the gaps between the problems", creating "an individual course for each pupil" (MCCME). A circle teacher calls an unmodified sheet "ineffective, since extremely few children can solve it sensibly without additional motivation and explanation" (Kovaldzhi2015).
- *Explanation first, machine second.* The Go teacher reviews games with his own view first (Djepov2018).
- *Resistance and error.* The judo partner makes a throw work or fail (DeCree2026). Machine sparring partners raised ratings most where human partners were scarce, but left players worse at exploiting human errors (Gaessler2023).
- *Stand-ins found:* workbooks with answer keys and scripted lessons (the Steps Method's last step is written "for the independent learner"); puzzle servers; engines as opponent and analyst; recordings of oneself and a co-written practice map in music (AntoniniPhilippe2020, MateosMoreno2024); a visible list of named techniques with a periodic prompt to stop and look at it (Schoenfeld1979); levels that restrict the tools (Linehan2014).
- *Not found:* a stand-in for the oral check that looks for the gist, or for judging readiness from whole work.

**What it means for Archē.** For the design question on what must stand in for a teacher (#33): checking correctness is the easiest job to replace and the only one H20 assigns. Judging readiness, the next hint and the conversation about the gist have partial stand-ins at best. Two cheap stand-ins have some support: Schoenfeld's list and prompt, and authored hints in place of answers (J8). The leaflet tradition also avoids counting solved problems in public (MCCME), which bears on P1.

[expert testimony and observation; one small controlled study; other: Russian specialised-school and circle pupils, club chess players, Go academy students, judo (historical), rated chess players, conservatory students; undergraduates; H19, H20, H22, H24, P1; sources: ChessSteps, Davidovich2008, MCCME, Kovaldzhi2015, Djepov2018, DeCree2026, Gaessler2023, AntoniniPhilippe2020, MateosMoreno2024, Schoenfeld1979, Linehan2014]

**Confidence:** medium that a person does these jobs; low on what stand-ins achieve.

### J12. Proof assistants in proof courses: at most small, confounded gains on paper, and one reported failure of transfer

**Found.** One search and the papers it led to found no randomised study; every study that measured proof skill without the tool had self-selected users and small groups, and in every one the tool gave a verdict on each step during the attempt.

- In a UK first-year proof course, 7 students who attended voluntary Lean workshops wrote more structured proofs on paper than 29 who did not; on an early test the difference was not significant (7.8 against 7.1, p = 0.10) (ThomaIannone2021, read in part).
- In Zurich, 5 Lean volunteers scored 46 against 34.9 out of 60 on the written exam (p = 0.006); the authors say "Our sample is too small to draw any significant conclusions", and warn of "the temptation to rely on automated tactics without fully understanding each step" (Bottoni2025, read in part).
- With Waterproof, a Coq-based tool, active users wrote more explicit proofs on paper, with no significant grade effect (p = 0.101) (Otte2026, read in part).
- In a small Coq course, students reportedly wrote worse proofs on paper than in Coq, and the authors blamed a scaffold that "continuously displays the available assumptions and current proof goals" and was "not carefully dismantled during the course" (Knobelsdorf2017, known only from Wemmenhove2022's account).
- Diproche, which checks a whole proof written in controlled German after it is submitted, was used by 228 students with no control group, "discarded for ethic reasons", and no unaided measure (Carl2022, read in part).

**What it means for Archē.** H20's checker is a stronger machine for correctness. Whether proving beside it carries over to proving without it is not established, and the one reported failure points at a scaffold never withdrawn. Our inference: the checker's running display should be withdrawn as a learner advances, and the profile should include proofs written and checked without it. None of these studies compares checking after a finished attempt with checking each step during it.

[observation (self-selected, small); undergraduates (first-year mathematics; prospective teachers); H20, H22; sources: ThomaIannone2021, Bottoni2025, Otte2026, Knobelsdorf2017, Wemmenhove2022, Carl2022, TranMinh2025]

**Confidence:** low.

## 4. The ticket's added questions

| Question | Answer | Where |
|---|---|---|
| Is technique practised before, beside or after whole pieces in each craft, and does that change with expertise? | Beside in every craft; before at first meeting in chess, judo and one music method; after (cut out of a piece) in music. In one large chess dataset stronger players gave more time to reviewing their own games and to puzzles; puzzles went with no faster gains than play. Testimony says analysing one's own work pays more with strength. | J1 |
| Does puzzle-game design (introduce alone, then combine) match problem-sheet sequences? | In shape yes (easy restart, rising peaks, a twist or failure case); in unit no (mechanic against topic and theorem); combination is a stated aim only in games. Neither is tested on learning. | J5, J6 |
| What does the person opposite the learner do, and what stands in? | Judges readiness from whole work, checks adversarially for the gist, gives the next hint, explains, resists and errs. Stand-ins exist for checking, sparring and staging; none for the gist. | J11 |

## 5. The case study's questions for field J

| Question | Verdict | Answer and evidence |
|---|---|---|
| **Q18** (blocks the design): which moves get a technique unit? | Answers in part | No craft gives every move a unit, and none leaves it to the learner alone. An editor drafts a small core, names a tail once moves are distinct and in use, gives many moves a name and drill and some a page, and leaves many unnamed (J2). A broad label did not transfer (Schoenfeld1979). A test of admission by teachability exists for machine-found concepts (Schut2023). The crafts favour option (b), a rule of tests, applied by an editor, with tiers; they are against option (a), all moves. Option (c), frequency, has partial support in judo's admissions; option (d), the learner, has none. |
| Q19: is a technique a kind apart, and authored or computed? | Answers in part | Both forms exist: computed pages over rule-tagged instances (Lichess), authored lessons with a search strategy (ChessSteps), cue-and-action rules (Schoenfeld1979), and a statement used as method (the induction leaflet, which proves the principle from well-ordering) (J3, J5). No comparison on learning. |
| Q22: what sits above a technique? | Answers in part | Families by purpose (Go tesuji; judo groups; Lichess categories), cue checklists (Schoenfeld's integer parameter), and "strategy" above "tactics" in circle teaching (Kovaldzhi2015). Choosing among siblings is trained on unlabelled mixed sets (J4). |
| Q23: is choosing what to apply a technique to part of it, and how is it recorded? | Answers in part | Crafts treat choosing as a separate ability: sport measures decision making apart from execution; Schoenfeld separates "how" from "when"; the Steps Method tests it on mixed workbooks and in games (J4). None records it per technique. |
| Q29: what counts as leaning on a technique, and when to push? | Bears weakly | Preference survived exposure to a better alternative (Schut2023). Leaning on a machine is the clearer case: learners chose substitution when allowed, and withholding answers removed the harm (J8). No source gives a rule for when to push. |
| Q67: repetition, variation, non-instances, spacing | Answers in part | Crafts repeat a subject with new instances, then return to it at a higher level (ChessSteps); variation helped only after the structure was pointed out (BraithwaiteGoldstone); bianshi varies a few things at a time (J6). In music, the proportion of correct repetitions, not their number, went with retention (Duke2009). In motor learning a moderate schedule beat both extremes in one small study (Landin1997), and the pooled benefit of interleaving shrinks to nothing in applied settings (Czyz2024a, Czyz2024b). Non-instances come after introduction, as failure cases. No numbers carry to proofs. |
| Q68: how to spend a finite supply of unseen instances | Answers in part | Crafts keep separate pools: labelled for teaching, unlabelled mixed for testing choice, whole performances as the final test (ChessSteps). Instances shown with the answer before the attempt teach less (J9). Chess and games generate instances freely; mathematics may not. |
| Q88: does a valid proof by another route say anything about not selecting a technique? | Bears weakly | Scoring against one canonical answer misread strong alternatives (Schut2023); a solved puzzle did not show the intended mechanic was understood (Scozzi2017). Neither settles what another route says. |
| Q161: order among techniques | Answers in part | Editor-drafted in chess and judo (judo's by the partner's safety, not by prerequisites); absent in Lichess and Go tesuji; one dependency stated in the leaflets (strong induction after induction, induction proved from well-ordering); computed in Butler2015, where it needed editor weights and stalled (J3). |
| Q162: what a technique entry holds | Answers in part | Recurring fields: name, cue or search strategy, the move, demonstration, instances across contexts, failures and wrong uses, near neighbours, and a summary (ChessSteps, GoSensei, Schoenfeld1979, MCCME). A name helps most when tied to structure, not to one example's surface (Catrambone1998). Entries vary in richness within one catalogue, which suggests optional fields over a fixed full schema (our inference). |

## 6. Verdicts on the hypotheses touched

| Hypothesis | Verdict from this field | Findings |
|---|---|---|
| H1 (knowing a result apart from near neighbours) | Supported for techniques, through failures and near neighbours | J6 |
| H3 | Sharpened: techniques below theorems fits the problem-sheet tradition; "every exercise shows where else" must act in teaching and after the attempt, not before; a facet of unprompted call-up is missing; no craft gives every move a unit | J1, J2, J4, J5 |
| H4 | Silent on the four kinds; supports failures and non-instances as material attached to a technique | J2, J6 |
| H8 | Machine-found concepts were taught to four experts; human reviewers defer to machine verdicts | J9, J10 |
| H10 | Review shown a machine verdict is biased toward it | J10 |
| H14, H16 | Free order of content did not cost learning in one learning game; computed orders needed an editor | J3, J5 |
| H17, H22 | Progress on a technique is judged in whole work; completion does not show understanding; learners misjudge their own learning beside a machine | J1, J5, J8 |
| H18 | Supported in its "some theorems, recommended" form; attempt-first supported | J5, J9 |
| H19, H24 | The person opposite does jobs no hypothesis assigns | J11 |
| H20 | "Checks it" supported in the form verdict plus explanation; "shows other approaches" not shown to teach by itself; "widens repertoire" untested; carry-over from proving beside a checker to proving without it unproven | J8, J9, J12 |
| H23 | Un-learning beside a machine hits choosing and monitoring first | J10 |
| P1 | The problem-sheet tradition avoids public counts | J11 |
| P3 | In tension with H20: the Go gains came through machine analysis at the time of study; protective hint content can be authored in advance | J7, J8 |

## 7. What was left out, and proposed follow-ups

**Left out, by choice or by limit.**

- *Crafts not swept:* surgery and other simulation-based training, aviation part-task training (field A holds part-task training), language drills against communicative teaching, programming exercises such as "katas", crossword and chess-problem composition, dance, and apprenticeship in trades. Writing and the arts are field N's.
- *Within crafts swept:* how music teaching names and counts its technical exercises (no source found); how Go professionals in training divide their time (no source found); the Kōdōkan's own materials; time shares in judo sessions by grade; controlled studies of kata against sparring (none found).
- *Machines:* translators post-editing machine output (no study measuring unaided skill found); "centaur" chess, where a human and an engine play together; studies of AI tutoring in general, which are field H's.
- *Sources that matter and could not be read in full* (flagged for the owner to fetch): Southwick2026 article text (embargoed in PMC until June 2027); Charness2005; Gobet and Campitelli 2007; Kumar2023 full text; Dratsch2023 full text; Gu, Huang and Marton 2004 on teaching with variation; Linehan2014's auxiliary material with its per-game lists of skills; Knobelsdorf2017.
- *Languages:* two Russian sources were read in Russian; no Chinese or Japanese source was read.

**Proposed follow-ups.**

1. For the first synthesis, with field G and the design question on exercises: a prototype that tests, on proofs, whether a technique's name on an item before the attempt changes success and later unprompted use (J4).
2. For field B or K: a search for controlled studies of proof checkers that withdraw their display, or that check only after a finished attempt, with unaided proof skill measured weeks later (J12).
3. For #33: J11's list of jobs and stand-ins, to be weighed with the reports on A, B, C, G, H and I.
4. For a second-wave teardown: Lichess's tagging and voting, and the Steps Method's workbooks, as working examples of technique units at scale (J2, J3).

## 8. Objections and answers

*The attack has not run yet.*

## 9. Sources and how they were read

### 9.1 The sources

"Used in" names the findings. Every source was met by an agent of this session; no claim rests on memory.

| ID | Source | How read | Used in |
|---|---|---|---|
| AbadRobles2020 | Abad Robles MT and others (2020). Effects of teaching games on decision making and skill execution: a systematic review and meta-analysis. IJERPH 17(2), 505. PMC7013807 | summary only (fetch tool); download hit a captcha | J1, J4 |
| AntoniniPhilippe2020 | Antonini Philippe R and others (2020). Conservatory musicians' temporal organization and self-regulation processes in preparing for a music exam. Frontiers in Psychology 11:89 | read in part (abstract, themes on technique, recordings and feedback, discussion) | J11 |
| Bastani2025 | Bastani H, Bastani O, Sungu A, Ge H, Kabakcı Ö, Mariman R (2025). Generative AI without guardrails can harm learning: evidence from high school mathematics. PNAS 122(26), e2422633122. Europe PMC PMC12232635; correction read in full (affiliation only) | read in full (main text; SI not read) | J8 |
| Bilalic2026 | Bilalić M, Graf M, Vaci N (2026). Computers and chess masters: the role of AI in transforming elite human performance. British Journal of Psychology 117(2), 585–609. White Rose eprint 220321 | read in part (background, methods, discussion, limits) | J7 |
| Blow2011 | Kumar M (2011). IndieCade: inside Jonathan Blow's puzzle design process. Gamasutra, 8 October | read in full (a journalist's report of a talk) | J5, J6 |
| Bottoni2025 | Bottoni ML, Cattaneo AS, Saçıkara E (2025). Teaching "Foundations of Mathematics" with the Lean theorem prover. arXiv:2501.03352 | read in part (abstract, sections 2.1, 4.1, 4.3, 4.4, 5.1–5.3) | J12 |
| BraithwaiteGoldstone | Braithwaite DW, Goldstone RL. Benefits of variation increase with preparation. Cognitive Science Society conference paper (year not printed; probably 2013) | read in full | J6 |
| Breed2024 | Breed R, Lindsay R, Kittel A, Spittle M (2024). Content and quality of comparative tactical game-centered approaches in physical education: a systematic review. Review of Educational Research | read in part (abstract, introduction, prior reviews, opening of discussion) | J1, J4 |
| Bucinca2021 | Buçinca Z, Malaya MB, Gajos KZ (2021). To trust or to think: cognitive forcing functions can reduce overreliance on AI in AI-assisted decision-making. CSCW 2021. arXiv:2102.09692 | read in part (sections 1, 3, 4, 6, 7; 5 skimmed) | J9 |
| Budzyn2025 | Budzyń K and others (2025). Endoscopist deskilling risk after exposure to artificial intelligence in colonoscopy: a multicentre, observational study. Lancet Gastroenterology and Hepatology 10(10), 896–903 (accepted manuscript, Warwick) | read in full (appendix not read) | J10 |
| Burgoyne2019 | Burgoyne AP, Nye CD, Macnamara BN, Charness N, Hambrick DZ (2019). The impact of domain-specific experience on chess skill: reanalysis of a key study. American Journal of Psychology 132(1), 27–38; and its supplement | read in part (main text sections; supplement tables) | J1 |
| Butler2015 | Butler E, Andersen E, Smith AM, Gulwani S, Popović Z (2015). Automatic game progression design through analysis of solution features. CHI 2015 | read in part (abstract, method sections, evaluation, comparison of progressions) | J3 |
| Carl2022 | Carl M, Lorenzen H, Schmitz M (2022). Natural language proof checking in introduction to proof classes: first experiences with Diproche. ThEdu'21, EPTCS 354 | read in part (abstract, sections 1–3, 5.1) | J12 |
| Casner2014 | Casner SM, Geven RW, Recker MP, Schooler JW (2014). The retention of manual flying skills in the automated cockpit. Human Factors 56(8), 1506–1516 | read in full | J10 |
| Catrambone1998 | Catrambone R (1998). The subgoal learning model: creating better examples so that students can solve novel problems. Journal of Experimental Psychology: General 127(4), 355–376 (third-party scan of the typeset article) | read in part (abstract, introduction, experiments 1–4 methods and results, general discussion) | J4, Q162 |
| Chaffin2004 | Chaffin R, Imreh G, Crawford M (2004). Practicing perfection: how a concert pianist prepares for a performance. Médecine des Arts 48, 33–35 (English author version) | read in full | J1 |
| Chaffin2009 | Chaffin R, Demos A, Crawford M (2009). Sources of variation in musicians' use of performance cues. 2nd International Conference on Music Communication Science | read in part (abstract to results) | J1 |
| Charness2005 | Charness N, Tuffiash M, Krampe R, Reingold E, Vasyukova E (2005). The role of deliberate practice in chess expertise. Applied Cognitive Psychology 19(2), 151–165 | abstract only (FLAGGED: full text closed) | J1 |
| ChessSteps | Brunia R, van Wijgerden C. The Steps Method: publisher's pages (chess-steps.com, stappenmethode.nl), fetched 30 November 2026 | read in full (those pages; the manuals and workbooks not seen) | J1, J2, J3, J4, J11 |
| Choi2025 | Choi S, Kang H, Kim N, Kim J (2025). How does artificial intelligence improve human decision-making? Evidence from the AI-powered Go program. Strategic Management Journal (accepted). arXiv:2310.08704 | read in part (setting, data, main results, mechanisms, age, discussion) | J7 |
| Czyz2024a | Czyż SH, Wójcik AM, Solarská P (2024). The effect of contextual interference on transfer in motor learning: a systematic review and meta-analysis. Frontiers in Psychology 15:1377122 | read in part | Q67 |
| Czyz2024b | Czyż SH, Wójcik AM, Solarská P, Kiper P (2024). High contextual interference improves retention in motor learning. Scientific Reports 14:15974 | read in part | Q67 |
| Daniels2022 | Daniels JS, Moreau D, Macnamara BN (2022). Learning and transfer in problem solving progressions. Journal of Intelligence 10(4), 85 | read in part (abstract, introduction, method, results 3.1, discussion) | J5 |
| Davidovich2008 | Davidovich BM, Pushkar' PE, Chekanov YuV. Mathematical analysis at School 57: a four-year course. Moscow: MCCME (in Russian; year lost in extraction) | read in part (contents, preface, "How we teach", course content, comments on grade-8 leaflets) | J1, J2, J5, J11 |
| DeCree2026 | De Crée C (2026). The Kōdōkan jūdō gokyō-no-waza: its history and pedagogy. Revista de Artes Marciales Asiáticas 21(1), 1–45 | read in part (sections 4–5, 8–11, 13, summary) | J1, J2, J11 |
| Djepov2018 | Djepov S (2018). Go Studies: A History of Adventure. European Go Federation | read in part (preface, interviews, schedule and review) | J1, J7, J11 |
| Dorichenko1997 | Dorichenko SA (ed.) (1997). Special mathematics course for grade 9 in leaflets. Matematicheskoe Prosveshchenie, series 3, issue 1, 38–75 (in Russian) | read in part (introduction and the induction leaflet) | J2, J6 |
| Dratsch2023 | Dratsch T and others (2023). Automation bias in mammography: the impact of artificial intelligence BI-RADS suggestions on reader performance. Radiology 307(4), e222176; and the RSNA news release | abstract only (FLAGGED); news release read in full | J10 |
| Duke2009 | Duke RA, Simmons AL, Cash CD (2009). It's not how much; it's how: characteristics of practice behavior and retention of performance skills. Journal of Research in Music Education 56(4), 310–321 (author's copy) | read in full | J1, Q67 |
| Ellington2000 | Ellington AJ (2000). Effects of hand-held calculators on precollege students in mathematics classes: a meta-analysis. PhD dissertation, University of Tennessee (basis of the 2003 JRME article, not read) | read in part (abstract, framework, results on operational skills and retention) | J8 |
| Engel1998 | Engel A (1998). Problem-Solving Strategies. Springer | table of contents only (Crossref chapter metadata) | J2 |
| FAA2013 | Federal Aviation Administration (2013). Safety Alert for Operators 13002: Manual flight operations | read in full | J10 |
| Fomin1996 | Fomin D, Genkin S, Itenberg I (1996). Mathematical Circles (Russian Experience). AMS; contents and foreword at cut-the-knot.org | contents and foreword read in full; chapters not opened | J2 |
| Gaessler2023 | Gaessler F, Piezunka H (2023). Training with AI: evidence from chess computers. Strategic Management Journal 44(11), 2724–2750; read as the working paper "Training with AI: competing against humans" | read in part (working paper: main effect, boundary conditions, blunders) | J7, J11 |
| Gajos2022 | Gajos KZ, Mamykina L (2022). Do people engage cognitively with AI? Impact of AI assistance on incidental learning. IUI '22. arXiv:2202.05402 | read in part (design and results of all three experiments, discussion) | J9 |
| GoSensei | Sensei's Library pages Tesuji, Tsumego, Joseki, Insei, fetched 30 November 2026 | read in part | J2, J6 |
| GoWiki | Wikipedia pages Joseki, Tsumego, Go proverb, Shape (Go), fetched 30 November 2026 | read in part | J1, J4 |
| Hayashida2012 | Narcisse E (2012). How drawing comics helped Shigeru Miyamoto make great Mario games. Kotaku, 13 April (quoting a Gamasutra interview with Koichi Hayashida, not obtained) | read in full; Hayashida's words known only from Kotaku's quotation | J5 |
| Jacques2018 | Jacques L (2018). What is teaching with variation and is it relevant to teaching and learning mathematics in England? Proceedings of the 9th British Congress on Mathematics Education, 104–111 | read in full | J6 |
| KillionDuke2025 | Killion MF, Duke RA (2025). The central strategy of music practice: a blow-by-blow account. Journal of Expertise 8(2–3) | read in part (abstract, method, results summary, discussion) | J1 |
| Kazemitabaar2023 | Kazemitabaar M and others (2023). Studying the effect of AI code generators on supporting novice learners in introductory programming. CHI '23. arXiv:2302.07427 | read in part (method, evaluation results) | J8 |
| Knobelsdorf2017 | Knobelsdorf M, Frede C, Böhne S, Kreitz C (2017). Theorem provers as a learning tool in theoretical computer science. ICER 2017 | known only from another source's account (Wemmenhove2022) | J12 |
| Kovaldzhi2015 | Koval'dzhi AK, Kanel-Belov AYa (2015). Mathematics lessons: leaflets and dialogue. arXiv:1502.01893 (in Russian) | read in part (sections 1–4, start of 5, 6) | J4, J11, Q22 |
| Kumar2023 | Kumar H, Rothschild DM, Goldstein DG, Hofman JM (2023). Math education with large language models: peril or promise? SSRN 4641653; AIED 2025 | abstract only (FLAGGED: full text not reached); second experiment search snippet only, not used | J9 |
| LaiMurray | Lai MY, Murray S. Teaching with procedural variation: a Chinese way of promoting deep understanding of mathematics. Author manuscript (UTS repository) | read in part (first 45%) | J6 |
| Landin1997 | Landin D, Hebert EP (1997). A comparison of three practice schedules along the contextual interference continuum. Research Quarterly for Exercise and Sport 68(4), 357–361 | read in part | Q67 |
| Lehmann2025 | Lehmann M, Cornelius PB, Sting FJ (2025). AI meets the classroom: when do large language models harm learning? arXiv:2409.09047v2 | read in part (studies 2 and 3) | J8 |
| Lichess | lichess-puzzler (tagger/model.py, tagger/cook.py) and lila (puzzleTheme.xml, PuzzleTheme.scala), fetched 30 November 2026 | read in part (model.py, theme files read in full; cook.py in part) | J2, J3, J4 |
| Linehan2014 | Linehan C, Bellord G, Kirman B, Morford ZH, Roche B (2014). Learning curves: analysing pace and challenge in four successful puzzle games. CHI PLAY '14, 181–190 (author version, UCC) | read in full (by the main session and one agent); auxiliary material not obtained (FLAGGED) | J5, J11 |
| Margulieux2012 | Margulieux LE, Guzdial M, Catrambone R (2012). Subgoal-labeled instructional material improves performance and transfer in learning to develop mobile applications. ICER '12 | read in part | J4 |
| MateosMoreno2024 | Mateos-Moreno D, Erlanson E (2024). Investigating one-to-one instrumental music lessons in relation to a training programme on Paul Harris' simultaneous learning. International Journal of Music Education 42(1), 148–160 | read in part | J1, J11 |
| MCCME | Golenishcheva-Kutuzova T and others. Basics of Mathematics in Problems, Part I. MCCME (English translation; partial PDF) | read in part (whole introduction and the induction leaflet) | J1, J5, J6, J11 |
| Morrison2020 | Morrison BB, Margulieux LE, Decker A (2020). The curious case of loops. Computer Science Education (accepted manuscript) | read in part (results, discussion, limitations) | J4 |
| Otte2026 | Otte, Bos, Commelin, Portegies (2026). Waterproof evaluation. arXiv:2606.26809 | read in part (sections 1–5; appendix B) | J12 |
| Pedersen2026 | Pedersen TA and others (2026). Learning and deskilling effects of artificial intelligence in colonoscopy among endoscopists with different levels of experience. Endoscopy 58(9), 1003–1014. PMC13552228 | read in full (supplement not read) | J10 |
| RohrerHartwig2023 | Rohrer D, Hartwig MK (2023). Spaced and interleaved mathematics practice. In Overson and others (eds.), In Their Own Words. APA Division 2 | read in full | J4 |
| Schoenfeld1979 | Schoenfeld AH (1979). Explicit heuristic training as a variable in problem-solving performance. Journal for Research in Mathematics Education 10(3), 173–187 | read in full | J2, J3, J4, J11 |
| Schut2023 | Schut L, Tomašev N, McGrath T, Hassabis D, Paquet U, Kim B (2025). Bridging the human–AI knowledge gap through concept discovery and transfer in AlphaZero. PNAS 122(13), e2406675122 (PMC12002201); and arXiv:2310.16410 v1 | read in part (both versions: concept definition, teachability, human evaluation) | J2, J9 |
| Scozzi2017 | Scozzi MV, Iacovides I, Linehan C (2017). A mixed method approach for evaluating and improving the design of learning in puzzle games. CHI PLAY '17 (White Rose eprint 130552) | read in full | J5 |
| Shen2026 | Shen JH, Tamkin A (2026). How AI impacts skill formation. arXiv:2601.20245 v3 | read in part (sections 1–5, 6 opening, 7) | J8 |
| Shin2021 | Shin M, Kim J, Kim M (2021). Human learning from artificial intelligence: evidence from human Go players' decisions after AlphaGo. Proceedings of CogSci 43, 1795–1801; and its online appendix (OSF) | read in full | J7 |
| Shin2023 | Shin M, Kim J, van Opheusden B, Griffiths TL (2023). Superhuman artificial intelligence can improve human decision-making by increasing novelty. PNAS 120(12), e2214840120 (arXiv:2303.07462) | read in full (main text; SI not read) | J7 |
| Southwick2026 | Southwick DA, Harwell KW, Wright G, Olsen JA, Ogles BM (2026). Not all practice is created equal: longitudinal evidence from over 40,000 chess players. Psychological Science 37(7), 514–523; and the authors' OSF registration vkryf (supplement, deviation table, README, code, output) | article abstract only (FLAGGED: embargoed); OSF materials read in part | J1, J7 |
| Sterkowicz2013 | Sterkowicz S, Sacripanti A, Sterkowicz-Przybycień K (2013). Techniques frequently used during London Olympic judo tournaments. arXiv:1308.0716 | read in part | J2 |
| ThomaIannone2021 | Thoma A, Iannone P (2022, online 2021). Learning about proof with the theorem prover LEAN: the abundant numbers task. International Journal of Research in Undergraduate Mathematics Education 8 | read in part (context, data, findings steps 1–2, limits) | J12 |
| TranMinh2025 | Tran Minh, Gonnord, Narboux (2025). Survey of tools for teaching proof. arXiv:2505.13472 | read in part (introduction, Lurch and Diproche paragraphs) | J12 |
| Wang2019 | Wang Y, Nguyen H, Harpstead E, Stamper J, McLaren BM (2019). How does order of gameplay impact learning and enjoyment in a digital learning game? AIED 2019 | read in part (abstract, introduction, background) | J5 |
| Wemmenhove2022 | Wemmenhove J and others (2022). Waterproof: educational software for learning how to write mathematical proofs. arXiv:2211.13513 | read in part (abstract, section 1, excerpts of 2) | J12 |

Sources met but not relied on: Gobet and Campitelli 2007 (known only from the authors' ChessBase summary); Hebert and others 1996 (search snippet only); Pinder and others 2011 (search snippet only); Pólya and Szegő's preface (MacTutor extract read in full; the book not opened); Kishōtenketsu and Blow's later interviews beyond the two read; Sarkar and others 2017 (title page only); Zeitz's book (not obtained); Dorichenko's English week-by-week book (publisher's description only).

### 9.2 Fetches refused or blocked

No web search was refused. Fetches blocked or failed included: Cloudflare or bot challenges at core.ac.uk, psychologicalscience.org, journals.sagepub.com, pnas.org, lichess.org blogs, newinchess.com, microsoft.com, discovery-pp.ucl.ac.uk and aut.ac.nz; HTTP 403 at escholarship.org (with a browser user agent), pure.mpg.de, research.vu.nl and SSRN; a reCAPTCHA at PMC for one article; connection resets at bura.brunel.ac.uk; web.archive.org blocked by the egress policy; the PMC full text of Southwick2026 under embargo; a GitHub API listing refused because that repository is outside this session's access; and one shell call refused by the permission check before it ran (a retry of the Sage pages with an Unpaywall query). Where a copy existed elsewhere it was used and labelled by what was actually read.

## 10. How this report was made

*To be completed after the attack.*
