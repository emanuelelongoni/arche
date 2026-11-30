<!-- STATE
Milestone: after the attack (1 December 2026, about 00:40 UTC). Session started 30 November about 22:20 UTC.
Done: plan; sweep wf_78c91f82-742 (4 agents); deep read wf_9f11fd75-d35 (3 agents); attack wf_e681a310-80e (4 agents, 92 objections, all answered in section 8, body corrected).
Next: one re-check agent confirms that every correction marked as made appears in the body; fix what it finds; remove this block; final commit "Field J report: complete".
Scratch notes and source texts live in the session scratchpad only; a fresh session should take this file as the record and rerun only the re-check.
Ledger: agent runs 11; about 2.74M subagent tokens; 86 web searches, none refused.
-->

# Field J report

Neighbouring crafts that train technique apart from repertoire, or train people beside stronger machines, surveyed for Archē. Ticket #23, first research wave, round one. Written on 30 November and 1 December 2026 by an unattended session.

**How to read it.** Section 1 is for the owner. Section 2 gives the labels. Section 3 gives the findings, each with its grade. Section 4 answers the three questions the ticket added. Section 5 answers the case study's ten questions for field J. Section 6 gives the verdict on each hypothesis touched. Section 7 says what was left out and proposes follow-ups. Section 8 records the 92 objections of the second agents and the answer to each. Section 9 lists every source and how it was read. Section 10 says how the report was made and what it cost.

## 1. Summary for the owner

**What was done.** Seven agents met about 80 sources on chess and Go, music, sport and judo, workers and learners beside stronger machines, puzzle-game design and Russian problem sheets; four more attacked the draft (92 objections, all answered). No source studied adults who study mathematics for years for its own sake, and almost none used proofs. Every step from a craft to Archē below is our inference.

**Findings, what each means, and confidence.**

1. *Chess, Go, judo and music practise technique beside whole performances and judge progress in whole work; problem sheets practise technique inside whole proofs* (J1; H3, H22). We infer: credit a technique from its unprompted use in the learner's own proofs. In one large chess dataset (observational), engine reviews of games and video lessons went with faster rating gains per hour than playing; puzzles did not. Medium for the pattern; low to medium for the chess comparison.
2. *Crafts draft a core of named techniques by editors' judgement, with no stated test, and keep a long named tail; many moves get a name and a drill, few a page* (J2; Q18; H3, H4, H11). No craft gives every move a unit. Medium; low for proofs.
3. *A technique's page can be computed from tagged instances, corrected by users* (J3; Q19). Low to medium.
4. *Crafts teach with the technique's name and test choice without it* (J4; H3, H22). A name on a problem gives the choice away, so H3's "every exercise shows where else" goes against the evidence for exercises before the attempt. Labelled steps in worked examples helped transfer in some designs. Medium.
5. *The puzzle-game order (introduce alone, practise, combine, escalate) is documented; no test inside games was found; its parts have mixed results elsewhere. Problem sheets share its shape, not its unit* (J5; H3, H18). Medium.
6. *Some crafts teach a technique through its failures and near neighbours* (J6; H1, H3). Untested. Low.
7. *Go decision quality rose after open engines appeared, more among players with access than among those in military service* (J7; H20). Medium; how players used the engines was not observed.
8. *An assistant that handed out answers lowered unaided scores in two of four studies; harm followed substitutive use* (J8; H20, H22). Medium; controlled tests within a week, most within one session.
9. *A verdict on the learner's attempt with an explanation, or an explanation without the answer, taught; showing the correct answer after the attempt taught little* (J9; H18, H20). Low to medium.
10. *Sixteen pilots did worse on the cognitive parts of manual flight than on hand-flying; experts deferred to wrong machine advice (abstract only)* (J10; H8, H23). Low.
11. *In every taught craft found, a person does jobs the hypotheses give to the engine only in outline: judging readiness from whole work, the adversarial oral check, the next hint* (J11; H19, H22, H24). No stand-in was found for the oral check or for judging readiness. Medium.
12. *Learning proof with a proof assistant: gains on paper of unknown size; transfer to paper weak in one course (second-hand)* (J12; H20). Low.

**What stays unknown.** Controlled tests of unaided skill more than a week after practice beside a machine; tests of the puzzle-game order inside games; whether a technique name before the attempt changes later unprompted use on proofs; anything about the fixed audience.

**Ideas not considered before.** A facet of unprompted call-up in H3 (our inference, low). Machine review of the learner's finished work as core practice. Technique tags corrected by learners. "Find the mistake" items in every technique. Unlabelled problems held back to measure choice. Withdrawing a checker's running display of goals as a learner advances.

## 2. Labels and grading

- **H1–H27** are the hypotheses of the vision statement. **P1–P9** are its nine unruled proposals, numbered as in the case study (its section 1.2): P1 no points or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made, not when a learner acts; P4 three content states; P5 a unit is one thing of one kind, with explanations, examples and exercises attached and the lesson computed; P6 every connection carries a checkable reason; P7 estimated hours stay out of the daily view; P8 alternative formal proofs in Archē's own Lean project; P9 gaps on routes set the build order.
- **J1–J12** are this report's findings. **Q18, Q19, …** are the case study's questions (its section 5).
- **Technique, repertoire, drill.** A *technique* is a named, reusable move (a chess fork, a judo throw, a proof by induction). *Repertoire* is the stock of whole pieces a practitioner can perform (games, pieces of music, bouts, proofs of theorems). A *drill* practises a technique apart from a whole piece.
- **Kind of evidence:** controlled study (an experiment with a comparison group; "meta-analysis" when many are pooled); observation (no manipulation, including archives, natural experiments and analysis of games, code or course materials); expert testimony (a practitioner's or designer's account, a narrative review, a method's own literature); our own inference.
- **Who was studied:** school pupils, undergraduates, mathematicians, or "other:" with the exact population. No source studied the fixed audience: adults who study proof-based mathematics for years for its own sake.
- **Inference.** Every step from a craft to proving is our own inference. Each such step in the findings is marked "our inference" or "we infer".
- **How a source was read** (section 9): read in full; read in part (which parts); abstract only; search snippet only; summary only (fetch tool: a model's account of a page, not the page); known only from another source's account; recalled, not opened. "Read" means an agent downloaded the file and read the extracted text. No label was raised after the fact. A few facts came from the attacking agents' own searches; they are labelled "search snippet only (attack)".
- **Numbers.** *d* or *SMD* is a difference between groups in standard deviations: about 0.2 is small, 0.5 medium, 0.8 large. *r* is a correlation from −1 to 1. *β* is a regression coefficient. *ES* is an effect size as the source reports it. *p* is the probability of a result at least as extreme if there were no effect.

## 3. Findings

### J1. Chess, Go, judo and music practise technique beside whole performances and judge progress in whole work; problem sheets practise technique inside whole proofs

**Found.**

- *Chess, observed at scale.* A study followed 44,213 new Chess.com accounts, starting near a rating of 650, for six months (Southwick2026; the article as abstract only; the authors' open data, code and output read in part). Players spent 90.4% of their time playing games, 4.6% on requested "game reviews", 4.0% on tactics puzzles and 1.0% on video lessons. A Chess.com game review is an engine's analysis of a game, with a machine "coach", and free accounts get one a day (search snippet only (attack); the study's own files do not describe it). Per estimated hour, rating gains over time were larger for reviews (coefficient 4.41) and lessons (5.21) than for games (0.79); puzzles (0.73) did not differ from games (p = .67). Any puzzle use at all went with gains, so the null is about extra hours, not about puzzles being useless. In an exploratory split by starting rating, reviews' per-hour gain fell from 6.46 to 2.25 from the lowest to the highest band but stayed several times that of games; puzzles were worse than games below 400 (p = .036) and indistinguishable above. Players who started at 2,000 or more (a small group, Welch df about 113) spent more time on reviews (14.3% against 3.8% below 200) and on puzzles (7.6% against 2.9%). Limits: players chose their own activities, and membership tier probably decides access to reviews; hours were estimated from counts at a fixed time per event (2.38 minutes per review, 2.12 per lesson), so the reviews and lessons figures would shrink if real sessions were longer (at their full length of 10.28 minutes, lessons fall to about 1.07, a little above games); players gave one to three intervals (mean 2.2); the authors' reading that reviews are the truest deliberate practice was formed after seeing the data (their deviation table). The abstract's "3.61× advantage" pools reviews, lessons and puzzles and is a ratio of two interaction terms.
- *Chess, retrospective.* Among tournament players, hours of solitary serious study were the strongest predictor of rating; grandmasters reported about 5,000 hours in their first decade, about five times intermediate players (Charness2005, abstract only). Study and tournament hours loaded on one factor; entered separately, tournament play added under 1% of variance beyond study (Burgoyne2019, read in part). What "serious study" contained is not reported in what was read.
- *Chess, a course.* The Steps Method, a six-step Dutch course written mainly for children's chess classes, teaches one tactical subject per lesson with workbook pages of twelve puzzles, beside playing games. A student moves on when the lessons show in their own games: "When a student only solves chess puzzles, but never plays games, he/she won't be able to implement the learned knowledge into their games" (ChessSteps, the publisher's pages).
- *Go.* At a Beijing professional-track academy a participant's day held a rapid game, two league games, two problem tests and a review session (Djepov2018).
- *Judo.* In 1895 the Kōdōkan, whose only teaching aid for a fast-growing membership had been kata (pre-arranged forms), set out a graded list of single throws (the gokyō), most of them never in kata; it was revised in 1920. A 1908 text says kata lack techniques needed for randori (free sparring). A modern scholar judges that starting "with a single throw that is broken up into pieces" is more effective (DeCree2026). Throws are drilled singly and used freely in randori.
- *Music.* Seventeen advanced piano students practised a three-bar passage as long as they liked and played it the next day. Practice time (r = .18), number of trials and number of correct trials did not predict next-day quality; the proportion of correct complete trials did (r = −.71, negative meaning better), and more incorrect complete trials went with worse (r = .48). The best three located each error precisely, varied tempo and repeated a spot "until … stabilized" (Duke2009, read in full; correlational). Six artist-level trumpet players isolated portions as small as two notes and reinserted them, and "expressive elements were present in every performance trial" (KillionDuke2025). A concert pianist attended to structure, then technique, then interpretation, then expression; a cellist did the reverse (Chaffin2004, Chaffin2009).
- *Sport.* The traditional order is technique before the game: "isolated drills before applying them into game-based settings". In a meta-analysis of 7 small studies, game-first teaching improved in-game decision making (ES 0.89, 95% CI 0.12 to 1.65; these figures from a fetch tool's summary, not checked against the paper) without a significant difference in execution; evidence graded low (AbadRobles2020; Breed2024, read in part).
- *Mathematics problem sheets.* In the Moscow "leaflet" system the whole piece is a theorem whose proof the pupil assembles; techniques are rarely drilled apart (MCCME, Davidovich2008).

**Before, beside or after, and expertise.** Beside in chess, Go, judo and music. Before in traditional school sport, with game-first teaching as the tested alternative, and at first meeting in chess lessons, judo and one music method (MateosMoreno2024). After in music, where a hard spot is cut out of a piece being learned. Inside the whole, with little separate drill, in the problem-sheet tradition. With expertise, the one measured allocation shows stronger players spending more time on engine reviews and puzzles (Southwick2026); testimony says analysing one's own games pays more with strength (ChessSteps) and professionals locate technique more finely inside pieces (Chaffin2009). No study tested whether the best order changes with expertise.

**What it means for Archē.** We infer: the crafts judge a technique by its use in whole work, so a profile should credit a technique from its unprompted use in the learner's own proofs, not from technique exercises alone (H22). The chess data are about machine analysis of a finished game and named lessons, not about human self-review; they suggest (our inference, observational) that a machine's review of a learner's finished proof, with explanation, is worth a central place in practice (H20), and that this is machine work at use (P3). Whether Chess.com puzzles were technique drills or mixed sets is not known, so they say little about drill.

[observation (archival, large; retrospective); expert testimony; one correlational study; other: new online chess players, tournament chess players, children in chess classes (publisher's description), strong amateur Go players, judo (historical), advanced piano students, professional musicians, school and university physical-education pupils, Russian specialised-school pupils; H3, H20, H22, P3; sources: Southwick2026, Charness2005, Burgoyne2019, ChessSteps, Djepov2018, DeCree2026, Duke2009, KillionDuke2025, Chaffin2004, Chaffin2009, MateosMoreno2024, AbadRobles2020, Breed2024, MCCME, Davidovich2008]

**Confidence:** medium that whole work is the test in these crafts; low to medium on the chess activity comparison.

### J2. Crafts draft a core of named techniques by editors' judgement, with no stated test, and keep a long named tail; many moves get a name and a drill, few a page

**Found.**

- *Judo.* The teaching core was drafted by people: 42 throws in 1895, revised to 40 in 1920 with "the input of six of Kanō's leading students" (eight dropped, six added), ordered by ease of falling for the partner, ease of application and low risk. In 1982 the 8 throws dropped in 1920 were recognised again and 17 others were named ("newly named techniques"); 2 more followed in 1997 and 1 in 2017, for 68 recognised throws. Techniques developed outside the core were "mostly variations on existing techniques", and De Crée objects that the 2017 admission is "merely" a variation. The later categories have no teaching order: "It does not seem that pedagogical motives significantly infused the choice … nor how they are ordered". He proposes 25 more (DeCree2026). The core is 40 of 68 recognised throws. Named principles such as unbalancing (kuzushi) and distance (ma-ai) get no list entry and are taught through kata. One throw family made 14.8% of scored throws at the 2012 Olympics (Sterkowicz2013).
- *Chess.* Lichess, the largest open puzzle library, lists 25 tactical motifs in two tiers (14 "motifs" and 11 "advanced") and 19 named mate patterns. Every theme gets a practice set and a one-line description; 21 themes have a linked study chapter, 17 of them among the 25 motifs (Lichess, code read in part). The Steps Method's second step has 13 single-subject lessons and 9 more in a supplementary book (ChessSteps).
- *Go.* One index page of a community wiki lists about 25 to 30 named tactical moves (tesuji) grouped by purpose; it links to further indexes and to published tesuji dictionaries, so the catalogue is open-ended and community-built (GoSensei, index page only).
- *Mathematics.* A circle book gives a few elementary techniques chapters of their own (parity, pigeonhole, invariants, induction) beside topic chapters (Fomin1996, contents only); Engel's problem book has six strategy chapters and eight topic chapters (Engel1998, contents only). At School 57, induction is the one technique-named mandatory leaflet (Davidovich2008, Dorichenko1997). In a seven-student experiment the heuristic "subgoals" did not transfer on one test problem; the author blames thin instruction (five practice problems) and calls subgoals "merely a convenient label for a whole class of related but different skills" (Schoenfeld1979).
- *Machines.* Concepts found inside AlphaZero were kept for teaching only if a naive student network trained on a concept's example positions improved on unseen ones, and if the concept was new (Schut2023). That is a stated test for admitting a unit, applied to networks, not people.

**What it means for Archē.** On Q18, no craft gives every move a unit, and no human craft states a test for admitting one: cores are drafted by editors' judgement, tails grow by naming moves in use, and catalogues such as Go's are community-built. That is a tiered practice none of the case study's options names exactly. The crafts' drafted cores also run against H11's "no drafted canon", as practice, not as tested evidence. We infer: admit technique units on stated tests (a recognisable cue, reach across areas, perhaps teachability from instances), with a lighter tier of named tags below them; "narrow enough to have a cue" is a hypothesis from Schoenfeld's small study, not a finding.

[observation of documents and code; expert testimony; one controlled study of 7 undergraduates; other: judo syllabus (historical), Olympic judo athletes, Lichess puzzle library, Go wiki community, children in chess classes (publisher's description), Russian specialised-school pupils; H3, H4, H11, P5; sources: DeCree2026, Sterkowicz2013, Lichess, ChessSteps, GoSensei, Fomin1996, Engel1998, Davidovich2008, Dorichenko1997, Schoenfeld1979, Schut2023]

**Confidence:** medium for the counts as of 30 November 2026; low for carrying the pattern to proofs.

### J3. A technique's page can be computed from tagged instances, corrected by users

**Found.**

- Lichess seeds puzzle themes with rules in code: a fork, for example, is a move of the solver's piece that attacks more than one more valuable or undefended non-pawn piece. Rules assign 55 of the tagger's 58 declared kinds (coercion, simplification and zugzwang are not assigned). Some themes on the site are not in the tagger at all, and players can vote non-static themes up or down after solving ("themes that can't be voted by players" is the code's name for the static ones). Most theme pages are the filtered set plus one line of text (Lichess).
- In a mathematics puzzle game, concepts were computed as short sequences of solution features, combinations as longer ones, and a partial order from inclusion chose the next problem (Butler2015, read in part). With most weights left at a default and four adjusted, the computed progression matched an expert one on time played (median 184 against 199 seconds) but players completed fewer puzzles (median 8 against 10, r = 0.13). It "takes much smaller steps" than the expert's and, once new concepts ran out, chose "very similar levels over and over"; the authors suggest fixes they did not try. A designer had to define the concepts. Learning was not measured, and the authors "cannot be sure the progression had any effect on player engagement at all".
- The other pole: the Steps Method, according to its publisher, writes each lesson by hand, with a goal, prior knowledge, demonstration, exercises and a "search strategy" (ChessSteps). Schoenfeld's heuristics were written as cue and action: "When we see an integer parameter, we should calculate the values and see what happens" (Schoenfeld1979).

**What it means for Archē.** On Q19, both forms exist: computed pages over many instances, seeded by rules and corrected by users, and authored pages for teaching. In Lichess the tags change at use through votes; Archē could seed technique tags when a unit is made (P3) and let them be corrected later (our inference). On Q161, one computed order, given a designer's concepts and a few weights, matched an expert order on engagement while taking smaller steps; no source compares the forms on learning.

[observation of code and documents; controlled study with engagement outcomes only; other: Lichess puzzle library and its users, web players of a mathematics puzzle game; undergraduates (Schoenfeld); H4, H16, P3, P5; sources: Lichess, Butler2015, ChessSteps, Schoenfeld1979]

**Confidence:** low to medium.

### J4. Crafts teach with the technique's name and test choice without it

**Found.**

- *Labels in worked examples.* In randomised experiments with 90 to 180 undergraduates each, a label on a group of steps in worked examples improved solving of novel problems that needed those steps done differently (Catrambone1998, read in part). Three conditions were compared: a meaningful label tied to the example's objects, a meaningless symbol ("Ω") and none. For students with calculus, the symbol did about as well as the meaningful label (that contrast significant one-tailed), held up better after a week, and kept its advantage when roles in the problem were reversed, where the surface label lost its advantage. For weaker students only the surface label helped. No condition named the structure. In introductory programming, given labels beat none when practice problems differed from the examples (d = .59) but not when they matched (d = .10); labels learners wrote themselves did as well as given ones only with matched practice; tests were immediate, and a second outcome showed no effect (Morrison2020, read in part; Margulieux2012).
- *A name on the problem gives the choice away.* Chess: "Solving a chess problem with a subject is significantly easier than a problem without"; the Steps Method's mixed workbooks are "one big test to see if a student can implement the learned knowledge when no subject is given" (ChessSteps). Lichess offers single-theme sets and a "Healthy mix … Just like in real games" (Lichess). Russian circles: "a thematic sheet is in itself a strong hint" (I. S. Rubanov, quoted in Kovaldzhi2015, our translation). Interleaving research: "blocked practice allows students to infer the relevant concept or strategy needed to solve a problem before they even read the problem" (RohrerHartwig2023, read in full; they allow some blocked practice at first meeting). Go: "playing joseki is easy [but] choosing the right one is hard" (GoWiki).
- *Knowing and choosing.* In Schoenfeld's study (7 undergraduates), named heuristics with cue overlays, practised in blocks, beat the same problems scrambled and unnamed: all four treated students outscored all three controls. As a rule controls did not discover the techniques (one did, for one strategy). In think-aloud protocols, two treated students had a strategy available, with the list in front of them, and did not use it until a timed prompt; several posttest problems would "have gone unsolved" without the prompt (Schoenfeld1979, read in full). The design confounds naming, cue overlay, blocking and a prompt at test, and no unprompted test was given.
- Sport separates "technical skill (isolated skill tests)", "skill execution (in-game)" and "decision making", and teaching moves them differently (Breed2024, AbadRobles2020).

**What it means for Archē.** H3 says every proof and exercise shows where else its techniques appear. For an exercise before the attempt, the evidence goes against that wording: the name gives away the choice the exercise should practise and measure. In worked proofs and after the attempt, a label on a group of steps helped transfer in some designs. We infer: show technique names in worked proofs and in feedback, keep unlabelled problems for choice, and record choosing apart from executing. Whether "calling a technique up unprompted" is a fourth way of understanding a technique, beyond H3's three, rests on Schoenfeld's anecdotes and is our inference at low confidence. Catrambone does not show whether a name should describe the structure; that is open.

[controlled studies; undergraduates; expert testimony and controlled studies reported in a review; school pupils; other: children in chess classes (publisher's description), Lichess users, Go players, Russian circle pupils, physical-education pupils; H3, H18, H20, H22; sources: Catrambone1998, Morrison2020, Margulieux2012, ChessSteps, Lichess, Kovaldzhi2015, RohrerHartwig2023, GoWiki, Schoenfeld1979, Breed2024, AbadRobles2020]

**Confidence:** medium that a name on a problem gives the choice away; medium that labels in worked examples helped near transfer in some designs; low on the size of either for proofs.

### J5. The puzzle-game order is documented; no test inside games was found; its parts have mixed results elsewhere; problem sheets share its shape, not its unit

**Found.**

- Linehan and others analysed published play-through videos of Portal, Portal 2 (co-operative mode, the introduction and first three courses), Braid and Lemmings. One researcher, with no reliability check, counted for each puzzle the minimum number of actions and whether each was new (Linehan2014, read in full). The authors state the pattern as "relatively consistent across all four games" with exceptions: "each of the main skills are introduced separately … through a simple puzzle that requires little more than the basic performance of the new skill"; then puzzles mix it "with previously learned skills", and complexity rises "until the point at which the next new skill is introduced". Lemmings introduces most of its eight skills in the first seven levels and practises them over the next 23, and early levels restrict the player to one or two skills "so that the player is forced to solve the puzzle with that specific skill". The authors say whether this order is best "is an empirical question". No learning was measured.
- The follow-up watched 14 adults play Portal for 40 minutes (Scozzi2017, read in full). The authors read the overall pattern as players solving efficiently under this order, with no comparison group. The breakdowns were confined to a few early levels, mostly among the 7 novices: some finished a level "accidentally" ("I don't know how I did it"), and a misunderstanding from an early level resurfaced later despite a design meant to force the right move.
- Two searches, limited to games, found no study that compares this order with another inside a game on learning or transfer. Its parts have been tested elsewhere with mixed results: material introduced as isolated elements and then combined helped novices in small experiments (Pollock2002), and in a meta-analysis of 37 training studies parts practised in sequence did not transfer worse while difficulty raised in fixed steps did not help (Wickens2013); both known here only from search snippets (attack) and held by field A. A randomised study of difficulty order on Rubik's cubes found nothing (d = 0.11, 133 adults, 12 minutes; Daniels2022).
- Moscow leaflets share the shape: each "begins with sufficiently simple problems" and rises to "difficulty peaks … one in the middle and the other at the end"; "each subsequent leaflet begins with easy problems", so the staircase "never reaches the really difficult things, no matter how many leaflets are covered", which extra leaflets and the instructor are meant to overcome (MCCME). At School 57 mandatory problems are, as a rule, handed in in order, a leaflet must be closed before the next is accepted, and "sometimes it is prescribed to use a particular method" (Davidovich2008).
- The unit differs. A game introduces a *mechanic*. A leaflet introduces a *topic leading to a theorem*: "an outline of sorts for a mathematical paper of the definition-theorem-proof kind, in which the pupil is asked to fill in the missing proofs" (MCCME). Combining a new technique with earlier ones is a stated design aim in games; in the sheets it happens as later leaflets build on earlier results and as the teacher returns to earlier problems (MCCME, Davidovich2008). Sheets are blocked by topic, which by J4's own sources gives the method away, and a critic within the tradition says the format handles strategy poorly (Kovaldzhi2015).
- Designers add a late twist: Nintendo's four-panel structure (introduce, develop, a "change-up", conclude; Hayashida2012) and Jonathan Blow's late puzzle in which an established exemption no longer holds (Blow2011). The sheets put failure cases in the middle, not a twist at the end (J6).

**What it means for Archē.** Answering the ticket: our inference is that the puzzle-game pattern matches problem sheets in shape (easy restart, rising peaks), not in unit. Sheets organise by theorem and topic and give a technique its own unit only for a few elementary methods, which fits H3's ranking of techniques below theorems. For H18, the leaflet tradition has pupils discover everything at first, then adds books and lectures because discovery takes too long, with the order set by teachers; that is consistent with H18's limit to "some theorems" (testimony). Scozzi's breakdowns mean a checked solution shows that a proof works, not which technique the learner grasped (H20, H22).

[observation of games and course materials; expert testimony; one null controlled study; other: four commercial games, 14 adult regular gamers, 133 university-community adults, Russian specialised-school pupils; H3, H18, H20, H22; sources: Linehan2014, Scozzi2017, Pollock2002, Wickens2013, Daniels2022, MCCME, Davidovich2008, Kovaldzhi2015, Hayashida2012, Blow2011]

**Confidence:** low that no in-game test exists (two searches, games only); medium for the comparison of shape.

### J6. Some crafts teach a technique through its failures and near neighbours

**Found.** The Moscow induction leaflet asks the pupil to "Find a mistake" in three wrong inductions, tests well-ordering on the integers, and ends with strong induction as a sibling (MCCME; the same structure in Dorichenko1997). Blow tests each rule "with everything in your world" and ends a world with the one case where the regularity fails (Blow2011). A Go wiki's tesuji index links to pages on wrong moves and on how a tesuji differs from its neighbours (GoSensei, index page only; linked pages not read). Chinese "teaching with variation" (bianshi) uses three kinds of problem set: one problem with one condition varied, one problem solved several ways, and several problems solved one way; the rule is to vary what is not essential and hold what is, a few things at a time (Jacques2018, LaiMurray). Jacques cites evaluations reporting positive effects, which were not read (some in Mandarin); the one figure seen is a district pass rate that rose from 16% to 85% between 1979 and 1986, uncontrolled. In one randomised study of 215 undergraduates on one combinatorics concept, varied examples beat similar ones only after verbal preparation on the structure (p = .042, within a three-way interaction, immediate two-choice test); a diagram of the same structure did not produce the advantage, and without preparation there was none (BraithwaiteGoldstone, read in full).

**What it means for Archē.** H1 asks a learner to know a result apart from its near neighbours; some crafts do this for techniques with wrong uses and the case where the technique fails. That is consistent with H1; nothing measured its effect. We infer that the three bianshi sets map onto H3's "where else" (several problems, one method), H20's "other approaches" (one problem, several methods) and near neighbours (one condition varied), and that on Q162 an entry should hold failures and non-instances. On Q67, variety helped in one study only after verbal preparation.

[expert testimony; observation of materials; one controlled study of undergraduates; other: Russian specialised-school pupils, game designers, Go wiki community; school pupils (bianshi); H1, H3, H4; sources: MCCME, Dorichenko1997, Blow2011, GoSensei, Jacques2018, LaiMurray, BraithwaiteGoldstone]

**Confidence:** low.

### J7. Go decision quality rose after open engines appeared, more among players with access than among those in military service; chess gains were modest

**Found.**

- Decision quality of professional Go players, scored by an engine over 5.8 million moves, "improved comparatively little" for 66 years and rose after superhuman programs appeared in 2016–17. Novel moves, worse than others before (β = −0.608), closed most of that deficit after (interaction β = 0.515). About 40% of human moves matched the engine; the rest also improved (Shin2023, read in full; its evidence on moves after the 21st is in a supplementary figure not read).
- Korean professionals with access to engines narrowed their gap to the engine by 0.278 percentage points of win probability more than players cut off by military service for at least six months, after open-source engines that show win probabilities and variations appeared in October 2017 (p < .01). This is about 8% of the mean gap, for each player's first 50 moves only; no gain appeared after move 50. Over the earlier window, from AlphaGo's match to October 2017, the difference was not significant, but Choi2025 dates a public superhuman program to February 2017, inside that window. A placebo test before AlphaGo found no difference. The size of the military group is not reported, and those serving also lost play and study time (Shin2021, read in full).
- A study of 749,190 moves found the per-move gap to the engine's best move over the first 30 moves shrank by 0.756 percentage points (30.5% of the gap) after the February 2017 release, more for younger and weaker players, with growing agreement with the engine's top choices; the effect shrank as later moves were included (Choi2025, read in part). The engine judges moves by its own standard, so part of the gain is convergence on its style. A player said peer review of games "became almost meaningless" once the engine gave win probabilities.
- Chess: regional access to chess computers from 1970 to 2000 went with an annual rating about 11 points higher, predominantly for players weaker than the machine of the day and most where human partners were scarce; machine-trained players were worse at exploiting human blunders (Gaessler2023, working paper read in part). Among elite players, decision quality rose steadily, the youngest top players gained markedly in the late 1990s, and neural-network engines had no significant effect on the best (Bilalic2026, read in part).
- In all these, how players used the engines was not observed. In the Go academy the teacher "shows first what he is thinking about and then afterwards he checks if AI agrees" (Djepov2018). A strong amateur there warns that the engine "can lead you to misunderstand many many things, especially if you are not even a dan player yet" (Djepov2018).

**What it means for Archē.** Learning beside a stronger machine went with better unaided play in Go, and the Korean comparison ties part of the gain to access, for opening moves. The studies do not show how players used the engines or whether live analysis mattered more than precomputed lines, so they do not test P3. We infer that the H20 features most like the engines' use (recognising a learner's techniques, showing other approaches to the learner's own proof) may need machine work at use; checking a formal proof does not (it is a kernel check, H10). That tension between H20 and P3 is a reading of the vision text, not a finding of this field.

[observation (archival; natural experiments); expert testimony; other: professional Go players 1950–2021, Korean professional Go players 2014–2020, rated chess players 1970–2000, elite chess players 1985–2021, Go academy students; H20, P3; sources: Shin2023, Shin2021, Choi2025, Gaessler2023, Bilalic2026, Djepov2018]

**Confidence:** medium that Go play improved with engine access, in openings; low on why.

### J8. An assistant that handed out answers lowered unaided scores in two of four studies; harm followed substitutive use

**Found.**

- In a preregistered randomised trial with about 1,000 Turkish high-school pupils in four 90-minute sessions, a chat assistant that could give answers raised practice scores by 48% and lowered scores on a closed-book exam later in the same session, on problems "conceptually very similar" to the practice, by 17% of the control mean (−0.054 against 0.321). A version given the teacher's solutions and common mistakes and told to give hints, not answers, raised practice scores by 127% and did no better or worse than the no-AI control on the exam (−0.004, not significant). The two assistants differed in accuracy as well as answer-giving: the answer-giving one was right only 51% of the time. The authors' attribution to use as a "crutch" rests on correlational analysis. Pupils in neither arm perceived the difference; the hint arm thought it had done better (Bastani2025, read in full).
- 52 freelance or professional developers recruited through a crowd platform, learning a new library with an assistant that could write the code, scored 15.4% lower on a quiz straight after (d = 0.738) and were not significantly faster; the largest gap was in debugging. Three of six observed ways of using the assistant, those with cognitive engagement, "preserve learning outcomes even when participants receive AI assistance" (Shen2026, read in part).
- In two laboratory trials of learning programming, a language model made no overall difference to unaided learning; allowing copy and paste increased "substitutive but not complementary use" and lowered understanding of the topic. A field study over 4–5-week courses, using ChatGPT outages as an instrument, found worse later results with substitutive use (observational; homework not invigilated) (Lehmann2025, read in part).
- 69 novice programmers aged 10 to 17 who had a code generator for writing tasks, each followed at once by an unaided modification task, were not worse one week later without it; those with higher pre-test scores were better (Kazemitabaar2023, read in part).
- Calculators: across 53 school studies, paper-and-pencil skills tested without calculators were on average not hurt, with some negative subsets (Ellington2000, read in part).
- A counter-case for field H: a randomised trial with 194 physics undergraduates found a live language-model tutor, given authored solutions, more than doubled learning gains against in-class active learning (Kestin2025, search snippet only (attack)).

**What it means for Archē.** Harm followed use that substituted for the learner's own work, and was absent when the learner did the next step unaided. We infer that H20's checker and its "other approaches" must not do the learner's step. The guarded tutor was itself live AI and did no better than no AI on the exam; it does not test hints authored in advance, so it neither supports nor refutes P3. Learners' sense of how much they learned was wrong in one trial (H22).

[controlled studies; observation (one field study); school pupils (mathematics, Turkey; programming novices aged 10–17); other: freelance and professional developers, laboratory learners and graduate students in programming, physics undergraduates (search snippet only); meta-analysis of school pupils (calculators); H20, H22, P3; sources: Bastani2025, Shen2026, Lehmann2025, Kazemitabaar2023, Ellington2000, Kestin2025]

**Confidence:** medium; every controlled test came within a week and most within one session; none used proofs.

### J9. A verdict on the learner's attempt with an explanation, or an explanation without the answer, taught; showing the correct answer after the attempt taught little

**Found.**

- In three online experiments on nutrition judgements with volunteers and paid crowd workers (Gajos2022, read in part), deciding and then getting a verdict on that decision with an explanation taught more than bare correctness feedback in all three (0.325, 0.354, 0.320). In Experiment 3, an explanation shown before deciding, without the answer, taught as much (0.342 against 0.320, not significantly different). Deciding and then seeing the machine's recommendation (always correct) with its explanation, without a verdict on one's own answer, gave 0.121, no better than bare feedback (0.157); the authors suggest learners simply accepted or rejected it. Seeing the recommendation before deciding taught about as much as bare feedback (0.206 against 0.189). Tests were immediate.
- In a related study by the same group, making people decide first, or wait, before seeing a machine's answer raised their accuracy when the machine was wrong (overreliance fell significantly on one sub-decision only), yet left them below people with no machine on those cases. There was no learning measure, and the three ways of forcing were not distinguishable (Bucinca2021, read in part).
- In a preregistered study of 1,200 participants on mathematics problems, explanations written by a language model beat answers alone; "the benefits were largest for those who attempted problems on their own first", "but surprisingly this trend held even for" those who saw the explanation first (Kumar2023, abstract only; population and delay not stated; no effect sizes seen).
- Four former and current world chess champions solved puzzles, then saw AlphaZero's line, then solved new puzzles on the same concepts. In the journal version all four improved (0/12 to 5/12, 4/12 to 7/12, 3/12 to 5/12, and 6/16 to 7/15, the last one puzzle; the preprint gives the last as 38% to 44%); 8 of 13 concepts improved, 3 did not change and 2 got worse; there was no control group (Schut2023, read in part). The authors call it "a proof of concept" and name priming as a possible cause. They speculate that familiar strategies won out when players mentioned AlphaZero's move but did not play it (preprint).

**What it means for Archē.** H20's "checks it" has support in the form "verdict on the learner's own attempt plus why". Attempt-first was not shown necessary: an explanation before the attempt taught as much in two studies, and the attempt-first condition that showed the correct answer afterwards taught least. H20's "shows other approaches" (other valid proofs after a correct proof) was not tested by any source here. On Q29, there is no measured evidence; Schut's remark is the authors' speculation.

[controlled studies; one-group observation; other: online volunteers and crowd workers (nutrition), US crowd workers (nutrition), participants of unstated population (mathematics), four chess world champions; H18, H20; sources: Gajos2022, Bucinca2021, Kumar2023, Schut2023]

**Confidence:** low to medium.

### J10. Sixteen pilots did worse on the cognitive parts of manual flight than on hand-flying; experts deferred to wrong machine advice

**Found.**

- In one simulator session with sixteen airline pilots with long careers of automated flying, with no measure of earlier skill and no comparison group, hand-flying and instrument scanning were "mostly intact", but when asked to do the cognitive work of manual flight, "Only 1 pilot was able to complete the arrival, approach, and missed approach without committing any of the errors described". Errors went with task-unrelated thought (r = .56). Pilots who reported practising puzzling indications in recurrent training did no better; the authors suggest such practice covers only a few familiar failures (Casner2014, read in full). That the cognitive skills decayed is the authors' inference. Another study found long-haul pilots' fine manual control also degraded with less recent practice (Haslbeck2016, search snippet only (attack)). The regulator asks operators to schedule manual flying (FAA2013).
- Nineteen experienced endoscopists detected fewer adenomas without the machine (28.4% to 22.4%) during a period when they also used it (Budzyn2025, observational, read in full). A prospective study of 13 endoscopists, using polyp detection as a surrogate, found the machine raised the less experienced group's detection while in use and no change after it was removed (Pedersen2026, read in full).
- 27 radiologists of every experience level followed wrong machine suggestions: very experienced readers were correct on 82.3% of cases where the purported machine was right and 45.5% where it was wrong, after ten training cases in which it was always right; there was no unaided condition (Dratsch2023, abstract only).

**What it means for Archē.** We infer, from one cross-sectional study, that for H23's "prevent un-learning" the parts of a skill a machine does for the learner, such as choosing and tracking, need their own review on varied, unlabelled problems. For H8, if human reviewers defer to machine verdicts, who or what produced a proof does matter for how it must be reviewed (H10).

[observation; one controlled study (abstract only); expert testimony (regulator); other: airline pilots, endoscopists, radiologists; H8, H10, H23; sources: Casner2014, Haslbeck2016, FAA2013, Budzyn2025, Pedersen2026, Dratsch2023]

**Confidence:** low.

### J11. In every taught craft found, a person does jobs the hypotheses give to the engine only in outline

**Found.**

- *Judging readiness from whole work.* The Steps teacher moves a student on by watching their games (ChessSteps). At School 57 a new leaflet comes when "the previous assignment had been nearly completed by almost all pupils" (Davidovich2008).
- *The adversarial oral check, and finding "the gist".* "The pupil tries to convince the instructor that his/her argument is correct, while the instructor tries to find an error in it"; "the main goal of the instructor is not to find as many formal inaccuracies as possible, but to find out, together with the pupil, the gist of the matter" (MCCME).
- *The next hint, and an individual route.* Instructors give "additional simplifying questions" that "fill in the gaps between the problems", creating "an individual course for each pupil" (MCCME). A circle teacher calls an unmodified sheet "ineffective, since extremely few children can solve it sensibly without additional motivation and explanation" (Kovaldzhi2015).
- *Explanation first, machine second.* The Go teacher reviews games with his own view first (Djepov2018).
- *Resistance and error.* The judo partner makes a throw work or fail (DeCree2026). Machine sparring partners raised ratings most where human partners were scarce, but left players worse at exploiting human errors (Gaessler2023).
- *Learners with no person found:* puzzle-game players, Lichess and Chess.com users; the 44,213 Chess.com players improved with no teacher observed (Southwick2026).
- *Stand-ins found:* workbooks with answer keys and scripted lessons (the Steps Method's last step is written "for the independent learner"); puzzle servers; engines as opponent and analyst; recordings of oneself and a co-written practice map in music (AntoniniPhilippe2020, MateosMoreno2024); a visible list of named techniques with a periodic prompt to look at it (Schoenfeld1979); levels that restrict the tools (Linehan2014).
- *Not found:* a stand-in for the oral check that looks for the gist, or for judging readiness from whole work.

**What it means for Archē.** For the design question on what must stand in for a teacher (#33): H22 and H23 nominally cover judging readiness ("redrawn from their work"; the engine that deepens), H20 covers checking, and H16 and H23 the next step, but none says how. We infer that H19's study wholly within Archē goes against the practice of every taught craft found, in part, and that the crafts suggest the person opposite matters, which bears on H24's deferral of contact between learners and on keeping that conversation off the platform. Two cheap stand-ins have some support: Schoenfeld's list and prompt, and hints that withhold the answer (J8). The leaflet tradition avoids counting solved problems in public (MCCME), which bears on P1.

[expert testimony and observation; one small controlled study; other: Russian specialised-school and circle pupils, children in chess classes (publisher's description), Go academy students, judo (historical), rated chess players, new online chess players, conservatory students; undergraduates; H16, H19, H20, H22, H23, H24, P1; sources: ChessSteps, Davidovich2008, MCCME, Kovaldzhi2015, Djepov2018, DeCree2026, Gaessler2023, Southwick2026, AntoniniPhilippe2020, MateosMoreno2024, Schoenfeld1979, Linehan2014]

**Confidence:** medium that a person does these jobs in taught crafts; low on what stand-ins achieve.

### J12. Learning proof with a proof assistant: gains on paper of unknown size, and weak transfer to paper in one course

**Found.** One search and the papers it led to found no randomised study. Every study that measured proof skill without the tool had self-selected users and small groups, and in every one the tool gave a verdict on each step during the attempt.

- In a UK first-year proof course, 18 students who attended voluntary Lean workshops did not differ from 139 others on a week-2 test (7.8 against 7.1, p = 0.10) but scored higher on the final examination after adjusting for it (p = 0.002, partial η² = 0.06, "quite a small effect"); 7 Lean users wrote more structured proofs on paper than 29 others (ThomaIannone2021, read in part).
- In Zurich, 5 Lean volunteers scored 46 against 34.9 out of 60 on the written exam (p = 0.006); the authors say "Our sample is too small to draw any significant conclusions" and warn of "the temptation to rely on automated tactics without fully understanding each step" (Bottoni2025, read in part).
- With Waterproof, a Coq-based tool, active users wrote more explicit proofs on paper, with no significant grade effect (p = 0.101) (Otte2026, read in part).
- In a 2016 Coq course, students "were doing very well on assignments related to the first step while they faced more and more problems the farther away the assignments were from the proof in Coq"; a 2017 course by the same group withdrew the formal scaffold in stages (line-by-line comments, weakened comments, structure-faithful proofs, textbook proofs) and saw a from-scratch textbook proof rise from 38% to 53% against the earlier course, with about nine students and no control; "we do not have sufficient data yet to draw reliable conclusions" (BohneKreitz2018, read in part). Another account of the 2016 course says paper proofs lagged Coq proofs and blames a scaffold that "continuously displays the available assumptions and current proof goals" and was "not carefully dismantled" (Knobelsdorf2017, known only from Wemmenhove2022's account).
- Diproche, which checks a whole proof written in controlled German after it is submitted, was used by 228 students with no control group ("discarded for ethic reasons") and no unaided measure (Carl2022, read in part).

**What it means for Archē.** H20's checker is a stronger machine for correctness. Whether proving beside it carries over to proving without it is not established. We infer that the checker's running display of goals should be withdrawn as a learner advances (one small uncontrolled attempt showed mixed results), and that the profile should include proofs written without it. No study compares checking after a finished attempt with checking each step during it.

[observation (self-selected, small); undergraduates (first-year mathematics and computer science; prospective teachers); H20, H22; sources: ThomaIannone2021, Bottoni2025, Otte2026, BohneKreitz2018, Knobelsdorf2017, Wemmenhove2022, Carl2022, TranMinh2025]

**Confidence:** low.

## 4. The ticket's added questions

| Question | Answer | Where |
|---|---|---|
| Is technique practised before, beside or after whole pieces in each craft, and does that change with expertise? | Beside in chess, Go, judo and music; before in traditional school sport (game-first teaching is the tested alternative) and at first meeting in chess lessons, judo and one music method; after in music, where a hard spot is cut out of a piece; inside the whole, with little separate drill, in problem sheets. In one large chess dataset stronger players gave more time to engine reviews and puzzles; extra puzzle hours went with no faster gains than play, extra review and lesson hours with faster (observational). No study tested whether the best order changes with expertise. | J1 |
| Does puzzle-game design (introduce alone, then combine) match problem-sheet sequences? | In shape yes (easy restart, rising peaks), by our inference; in unit no (mechanic against topic and theorem). Combination is a stated design aim in games; in sheets it happens through later leaflets and the teacher. Games add a late twist; sheets put failure cases mid-sheet. No test inside games was found; the parts have mixed results in training research. | J5, J6 |
| What does the person opposite the learner do, and what stands in? | Judges readiness from whole work, checks adversarially for the gist, gives the next hint, explains, resists and errs. Stand-ins exist for checking, sparring and staging; none for the gist or for judging readiness from whole work. | J11 |

## 5. The case study's questions for field J

| Question | Verdict | Answer and evidence |
|---|---|---|
| **Q18** (blocks the design): which moves get a technique unit? | Answers in part | No craft gives every move a unit, so option (a) has no support. No human craft states a rule of tests (option (b)); cores are drafted by editors' judgement and tails grow by naming moves in use (closest to a tiered (c)); a stated test of teachability exists only for machine-found concepts (Schut2023). Option (d)'s per-learner status ("a unit until made unprompted") is practised: the Steps Method repeats a step until it shows in the student's games (J1, J2). Our inference: editor-applied stated tests with tiers, and a per-learner record of unprompted use. Broad labels may not transfer (Schoenfeld1979, small and confounded). |
| Q19: is a technique a kind apart, and authored or computed? | Answers in part | Both forms exist: computed pages over rule-seeded, user-corrected tags (Lichess), authored lessons with a search strategy (ChessSteps, by the publisher's description), cue-and-action rules (Schoenfeld1979), and a statement used as method (the induction leaflet, which proves the principle from well-ordering) (J3, J5). No comparison on learning. |
| Q22: what sits above a technique? | Answers in part | Families by purpose (Go tesuji; judo groups; Lichess's two tiers) and "strategy" above "tactics" in circle teaching (Kovaldzhi2015) look like option (a), a computed index or grouping; Schoenfeld's cue-and-action rules look like option (c), a cue field per technique. Crafts test choice among siblings on unlabelled mixed sets (ChessSteps, Lichess); interleaving research on school pupils supports training choice that way (RohrerHartwig2023); in Schoenfeld's small study, scrambled unnamed practice alone did not teach it (J4). |
| Q23: is choosing what to apply a technique to part of it, and how is it recorded? | Bears weakly | The evidence found is about choosing which technique to use (sport's decision making; Schoenfeld's "when"; mixed workbooks), which belongs to Q22. Nothing found concerns choosing the object or property to which a technique is applied. |
| Q29: what counts as leaning on a technique, and when to push? | Bears weakly | No measured evidence on techniques. Leaning on a machine is the clearer case: learners chose substitution when allowed, and harm followed it (J8). Schut's remark that familiar strategies won out is the authors' speculation. No source gives a rule for when to push. |
| Q67: repetition, variation, non-instances, spacing | Answers in part | Crafts repeat a subject with new instances, then return to it at a higher level (ChessSteps, by the publisher's description); variety helped in one study only after verbal preparation on the structure (BraithwaiteGoldstone); bianshi varies a few things at a time (J6). In one correlational study of 17 pianists, the share of correct full run-throughs, not how many there were, went with next-day quality (Duke2009). In motor learning, interleaved practice beat blocked with a medium effect on retention (0.63) and transfer (0.55); for adults the effect was medium and for older adults large, for under-18s negligible; in applied, mostly field studies it was small and mostly not significant (0.23 to 0.37) (Czyz2024a, Czyz2024b). A moderate schedule beat blocked and serial practice in one study of 30 basketball players, and its authors tie the best schedule to proficiency (Landin1997). Non-instances come after introduction, as failure cases. No numbers carry to proofs. |
| Q68: how to spend a finite supply of unseen instances | Bears weakly | Crafts with unlimited instances keep labelled and unlabelled pools, with whole performances as the final test (ChessSteps, publisher's pages). In one nutrition study, seeing the answer before deciding taught no more than bare feedback, but an explanation before deciding taught as much as feedback after (J9). Nothing found on rationing scarce instances. |
| Q88: does a valid proof by another route say anything about not selecting a technique? | Bears weakly | Schut scored against AlphaZero's single move, so a safer human alternative counted as a miss (Schut2023). Some novices completed a puzzle without understanding the mechanic it was built for (Scozzi2017). Neither settles what another route says. |
| Q161: order among techniques | Answers in part | Editor-drafted in chess courses and judo (judo's by ease of falling, ease of application and safety, not by prerequisites); a two-tier split with no order within tiers in Lichess; none in Go's catalogue. Where crafts draft an order they use it as a gate (Steps: repeat a step; School 57: close a leaflet before the next), which bears on options (b) against (d) and on H14. One dependency is stated in the leaflets (induction proved from well-ordering; strong induction after it). One computed order, given a designer's concepts and a few weights, matched an expert order on engagement while taking smaller steps (Butler2015). |
| Q162: what a technique entry holds | Answers in part | Fields found across catalogues, none of which holds all of them: name, cue or search strategy, the move, demonstration, instances across contexts, failures and wrong uses, near neighbours, and a summary (ChessSteps by the publisher's description, GoSensei, Schoenfeld1979, MCCME). Entries vary in richness within one catalogue (Lichess: one line for most themes, a chapter for some), which suggests optional fields over a fixed full schema (our inference). |

## 6. Verdicts on the hypotheses touched

"Against" means the evidence goes against the hypothesis as worded.

| Hypothesis | Verdict from this field | Findings |
|---|---|---|
| H1 (knowing a result apart from near neighbours) | Consistent with: some crafts teach techniques through failures and neighbours; outcomes untested | J6 |
| H3 | Against as worded for exercises before the attempt: showing where else a technique appears gives the choice away; supported for worked proofs and feedback. Techniques ranked below theorems fits the problem-sheet tradition. No craft gives every move a unit. A facet of unprompted call-up may be missing (our inference, low) | J1, J2, J4, J5 |
| H4 | The crafts keep families and cues above techniques, which bears on whether H4 needs a fifth kind (Q22); failures and non-instances belong with a technique | J2, J6 |
| H8 | Against in part: if reviewers defer to machine verdicts, who or what produced a proof matters for how it must be reviewed (abstract only); machine-found concepts preceded gains in four champions, uncontrolled | J9, J10 |
| H10 | Review shown a machine verdict is biased toward it (abstract only) | J10 |
| H11 | Against in practice: every taught craft found drafts its core and order by editors (testimony and documents, not tested) | J2 |
| H14 | Every taught craft found imposes an order and uses it as a gate; the only test of order found (Daniels2022) showed no difference | J2, J5, Q161 |
| H16 | One computed order matched an expert order on engagement with a designer's concepts and a few weights; learning not measured | J3 |
| H18 | Consistent with its limit to "some theorems" (testimony); attempt-first not shown necessary in this field | J5, J9 |
| H19 | Against in part (our inference): in every taught craft found, some study time is spent with a person whose key jobs have no stand-in | J11 |
| H20 | "Checks it" supported in the form verdict plus explanation; "shows other approaches" untested; carry-over from proving beside a checker to proving without it unproven; harm from a machine that does the learner's step | J8, J9, J12 |
| H22 | Credit techniques from whole work; a solved problem does not show which technique was grasped; learners misjudged their learning beside a machine in one trial | J1, J5, J8 |
| H23 | Suggested by one cross-sectional study: review the parts of a skill a machine does for the learner | J10 |
| H24 | The crafts suggest the person opposite matters, which bears on deferring contact between learners | J11 |
| P1 | The problem-sheet tradition avoids public counts | J11 |
| P3 | Not tested by this field; machine review at use went with gains in chess (observational), and H20's recognition features may need machine work at use (our inference) | J1, J7, J8 |
| P5 | Techniques exist both as authored units and as computed views over tagged instances | J2, J3 |

## 7. What was left out, and proposed follow-ups

**Left out, by choice or by limit.**

- *The nearest craft:* olympiad and problem-solving training, which trains named techniques (invariants, the extremal principle, pigeonhole) against whole problems. Only contents pages of two problem books were seen; nothing on how that training is organised or what it achieves was read.
- *Crafts not swept:* surgery and other simulation-based training; part-task training in general (field A holds it, including Wickens2013 and Pollock2002); language drills against communicative teaching; programming exercises; chess-problem composition; dance; apprenticeship in trades. Writing and the arts are field N's.
- *Within crafts swept:* how music teaching names and counts its technical exercises (no source found); how Go professionals in training divide their time (no source found); the Kōdōkan's own materials; controlled studies of kata against sparring (none found).
- *Machines:* translators post-editing machine output (no study of unaided skill found); "centaur" chess; the automation-bias and skill-decay reviews (Bainbridge 1983; Arthur and others 1998); the deliberate-practice meta-analyses beyond chess (Macnamara and others 2014); AI tutoring in general, which is field H's (Kestin2025 is a pointer for it).
- *Sources that matter and could not be read in full* (flagged for the owner to fetch): Southwick2026's article text (embargoed in PMC until June 2027); Charness2005; Gobet and Campitelli 2007; Kumar2023; Dratsch2023; Gu, Huang and Marton 2004 on teaching with variation; Linehan2014's auxiliary material with its lists of skills; Knobelsdorf2017; Haslbeck2016; Kestin2025.
- *Languages:* three Russian sources were read in Russian; no Chinese or Japanese source was read.

**Proposed follow-ups.**

1. For the first synthesis, with field G and the design question on exercises: a prototype that tests, on proofs, whether a technique's name on an item before the attempt changes success and later unprompted use (J4).
2. For field C or a follow-up of this report: olympiad and problem-solving training, how it orders named techniques against whole problems and what is known of its outcomes.
3. For field B or K: controlled studies of proof checkers that withdraw their display, or check only after a finished attempt, with unaided proof skill measured weeks later (J12).
4. For #33: J11's list of jobs and stand-ins, weighed with the reports on A, B, C, G, H and I.
5. For a second-wave teardown: Lichess's tagging and voting, and the Steps Method's workbooks, as working examples of technique units at scale (J2, J3).

## 8. Objections and answers

### 8.1 How the attack was run

Four fresh agents, none of which wrote the draft, were each given the pushed draft, the vision statement, the case study's questions and the saved texts of every source, and asked to show each finding in their scope wrong, overstated or unsupported, including the arithmetic. A1 took J1 to J3 and Q18, Q19, Q161 and Q162; A2 took J4 to J6 and Q22, Q23, Q67, Q68 and Q88; A3 took J7 to J10 and J12; A4 took the summary, the verdicts, the labels, the populations, J11, the inclusion test and omissions. They raised 92 objections (51 major), ran 12 searches between them, and listed what they tried and could not break (8.3). Every objection is answered below. "Accepted" means the body was corrected as stated.

### 8.2 The objections

| ID | Target | Objection | Answer |
|---|---|---|---|
| A1-1 | J1, summary 1, §4 | "Beside in every craft" is false: leaflets practise technique inside proofs; sport's traditional order is before. | Accepted: J1 now names the crafts where it holds and gives sport and leaflets separately. |
| A1-2 | J1, summary 1 | Chess.com "reviews" are engine reviews, not self-review; membership tier is a confound. | Accepted: J1 says what a review is (search snippet only (attack)), names the confound, and moves the Archē reading to machine review at use (H20, P3). |
| A1-3 | J1 | Equating puzzles with technique drill is unmarked inference; lessons did well. | Accepted: the mapping is dropped; J1 says the puzzle mode is unknown and reports lessons. |
| A1-4 | J1, §4 | The rating-band results were left out. | Accepted: added, marked exploratory. |
| A1-5 | Summary 1, J1 | "No better than playing" holds per extra hour only; any puzzle use went with gains. | Accepted: "per estimated hour" kept throughout; the any-use result added. |
| A1-6 | J1 numbers | 4.41 not 4.42; lessons at full length is 1.07; reviews are equally fragile to the time conversion. | Accepted: all three corrected. |
| A1-7 | J1 | Expert group size and attrition omitted. | Accepted: both added. |
| A1-8 | J1 judo | Gokyō throws were mostly never in kata; the 1895 motive was growth; "broken into pieces" is the modern scholar's view. | Accepted: rewritten as suggested. |
| A1-9 | J2 judo counts | 40+17+2+1 is not 68; the 8 re-recognised throws were missing; "committee" is not the source's word. | Accepted: counts and wording corrected; De Crée's objection to 2017 added. |
| A1-10 | J2, summary 2 | No unnamed move is shown; "Nameless tesuji" is a proper name. | Accepted: the claim and that reading are removed. |
| A1-11 | J2, Q18 | "Small, drafted" fails for Go and Lichess; Engel has six strategy chapters of fourteen. | Accepted: J2 distinguishes drafted cores from community catalogues; Engel corrected. |
| A1-12 | J3, Q19 | Lichess themes are voted on by players and some are not in the tagger; 55 of 58, not 54. | Accepted: J3 and Q19 rewritten; "done once" removed. |
| A1-13 | J3, Q161 | Butler claims parity "with minimal manual tuning"; the stalling was a later limitation; fewer puzzles completed was omitted. | Accepted: J3, Q161 and H16 rewritten; the puzzles-completed result added. |
| A1-14 | Q18 | No craft states a rule of tests; option (d) is a per-learner status and is practised. | Accepted: Q18 rewritten as suggested. |
| A1-15 | J2, Q18 | Schoenfeld blames thin instruction; "narrow enough to have a cue" goes beyond him. | Accepted: his reason added; the rule marked a hypothesis. |
| A1-16 | Population tags | The Steps Method is written for children. | Accepted: every tag changed. |
| A1-17 | J3, Q162 | Steps lesson structure is from the publisher's description; "recurring fields" overstates. | Accepted: both qualified. |
| A1-18 | Q161 | Lichess has two tiers; judo uses three criteria; drafted orders act as gates. | Accepted: Q161 rewritten. |
| A1-19 | Summary 1, Q18 | Archē consequences in the summary are unmarked inference; confidence too high. | Accepted: marked; confidence split. |
| A1-20 | J1 quote | The quote is from the deviation table; the reading formed after data. | Accepted: J1 says so. |
| A1-21 | J1 Burgoyne | Study and tournament hours were separated in regression. | Accepted: corrected. |
| A2-1 | J5, summary 5, §1, §4 | "Never tested on learning" is false for the order's parts in training research. | Accepted: J5 and the summary now say no test inside games was found and the parts have mixed results (Pollock2002, Wickens2013, search snippet only (attack)); confidence lowered. |
| A2-2 | J5, Q88 | Scozzi's main reading (players learned efficiently) was omitted. | Accepted: added; Q88 reworded. |
| A2-3 | J5, H14/H16 | Wang2019's free order barely varied order and its fixed order interleaved topics. | Accepted: Wang2019 removed from J5 and from the verdicts. |
| A2-4 | J4, Q162 | Catrambone never tested a structural label; for weak students only the surface label helped. | Accepted: rewritten; the structural-label advice removed from Q162 and marked open. |
| A2-5 | J4 Catrambone | "Hurt" overstates; one-tailed contrast; calculus students only for the delay. | Accepted: all three corrected. |
| A2-6 | J4, summary 4 | Morrison's null half, immediate tests and null second outcome omitted. | Accepted: added; summary says "in some designs". |
| A2-7 | J4, summary 4, ideas | Unprompted call-up "found" rests on anecdotes of two students who never faced an unprompted test. | Accepted: rewritten as anecdote; the facet is marked our inference, low. |
| A2-8 | Q22 | Crafts test choice on mixed sets; they do not show training; options not addressed. | Accepted: Q22 rewritten with the options. |
| A2-9 | Q23 | Q23 asks about choosing the object a technique is applied to, not which technique. | Accepted: verdict now "bears weakly". |
| A2-10 | Q67 | Only the applied subgroup was reported; adults showed a medium effect. | Accepted: full results given. |
| A2-11 | J6, summary 6, Q67 | Only verbal preparation helped; a diagram did not; one concept, p = .042. | Accepted: all three places corrected. |
| A2-12 | J6, H1 | Few sources; nothing measures understanding; Go pages read as link titles. | Accepted: "some crafts"; H1 "consistent with"; GoSensei labelled index page only. |
| A2-13 | J6 bianshi | Jacques cites positive evaluations not read; the pass-rate figure needs context. | Accepted: rewritten. |
| A2-14 | J5, §4 | The sheets are blocked by topic and sometimes prescribe a method; critics within the tradition. | Accepted: added. |
| A2-15 | §4 | "Twist" equates mid-sheet failure cases with a late twist; sheets do combine through later leaflets. | Accepted: §4 and J5 corrected; shape match marked inference. |
| A2-16 | J5 details | Problems, not leaflets, are handed in in order; the staircase quote was cut. | Accepted: both corrected. |
| A2-17 | J5 Linehan | Pattern stated for all four games; Lemmings practises over 23 levels; data limits. | Accepted: all three corrected. |
| A2-18 | Q68 | Rests on publisher pages and a nutrition study; does not answer rationing. | Accepted: verdict "bears weakly"; rewritten. |
| A2-19 | Q67 | Duke: incorrect trials did correlate; Landin's extremes were blocked and serial. | Accepted: both corrected. |
| A2-20 | §9 labels | Four "read in part" labels name no parts. | Accepted: parts named; Landin1997 checked and labelled read in full (the saved text holds the whole article). |
| A3-1 | J9, summary 9 | Explanation before deciding taught as much as verdict after in Experiment 3. | Accepted: J9 and summary rewritten. |
| A3-2 | J9, H18 | Attempt-first is not supported; the attempt-first AI condition taught least. | Accepted: H18 verdict now "attempt-first not shown necessary". |
| A3-3 | J9, H20 | Update showed the correct answer, not an alternative approach; H20's "other approaches" untested. | Accepted: rewritten; H20 row says untested. |
| A3-4 | J8, summary 8 | Two harms and two nulls; the moderator is substitutive use. | Accepted: headline and summary rewritten. |
| A3-5 | J8 Bastani | Arms differed in accuracy; exam was same-session near transfer; mechanism correlational. | Accepted: all added. |
| A3-6 | J8, P3 | The guarded tutor was live AI; it does not test authored hints; Kestin2025 counter-case. | Accepted: P3 inference dropped; Kestin2025 added as search snippet only (attack). |
| A3-7 | J7, P3 | Use of engines unobserved; checking a formal proof is not AI spending. | Accepted in substance: J7 says the studies do not test P3; the H20–P3 tension is kept only as a reading of the vision text, limited to recognition and other approaches. |
| A3-8 | J7 Shin2021 | A public engine existed from February 2017, inside the "AlphaGo" window. | Accepted: "alone" deleted; the overlap stated. |
| A3-9 | Summary 7, J7 | Control was cut off at least six months; non-significance is not "did not improve"; the effect is a difference of about 8%. | Accepted: rewritten as a difference, with size and scope. |
| A3-10 | J7 | Gains sit in early moves in both sibling studies; Shin2023's later-move evidence is in an unread figure. | Accepted: added. |
| A3-11 | J7 Choi | 30.5% is a shrinking gap to the engine, partly convergence on its style. | Accepted: rewritten. |
| A3-12 | J10, H23 | One cross-sectional session; "decayed" and "first" not observed. | Accepted: headline, summary and H23 rewritten; "first" dropped. |
| A3-13 | J10 Casner | "A few familiar failures" is the authors' explanation, not the variable. | Accepted: corrected. |
| A3-14 | J10 | Sizes, surrogate measure and Dratsch's between-case comparison not stated. | Accepted: all added. |
| A3-15 | J9 Bucinca | Overreliance fell significantly on one sub-decision; still below no-AI. | Accepted: corrected. |
| A3-16 | Q68 | J9 does not show answer-first teaches less. | Accepted: removed; Q68 rewritten. |
| A3-17 | Q88, Q29 | "Misread strong alternatives" is not in Schut; Q29 rests on speculation. | Accepted: both rewritten as suggested. |
| A3-18 | J9 Schut | Versions differ; 2 of 13 concepts declined; the fourth player gained one puzzle. | Accepted: all stated. |
| A3-19 | J12 Thoma | The p = 0.10 test was a baseline on different groups; the exam result was omitted. | Accepted: rewritten with the exam result. |
| A3-20 | J12, summary 12 | Size is unknown, not small; Knobelsdorf's contrast is within students. | Accepted: rewritten. |
| A3-21 | J12, §9 | BohneKreitz2018 was downloaded but not cited; it holds the primary account and a staged withdrawal. | Accepted: added (read in part); the withdrawal advice tempered. |
| A3-22 | Summary unknowns, J8 | Lehmann's 4–5-week field study; most tests were same-session; copy-paste lowered understanding. | Accepted: all added. |
| A3-23 | J8 Shen | Recruitment and timing; three engaged use patterns preserved learning. | Accepted: added. |
| A3-24 | J7 | "Flat"; novel moves still slightly worse; "only"; Bilalić's junior gains; quote attribution; Southwick's "Used in". | Accepted: all corrected. |
| A4-1 | Summary unknowns, §7 | Controlled tests of drill against whole performance exist (sport; part-task training). | Accepted: the line is replaced; Wickens2013 named in §7 and J5. |
| A4-2 | J1, summary, P3 | Reviews are engine reviews; link to P3. | Accepted: see A1-2; P3 row now cites J1. |
| A4-3 | J9, summary, H18 | Same as A3-1 and A3-2. | Accepted: see there. |
| A4-4 | Summary 8, J8 | Same as A3-4; "did not notice" rests on one study. | Accepted: see A3-4; "in one trial" added. |
| A4-5 | J1, H17 | Nothing in J1 concerns connections (H17). | Accepted: H17 removed from J1, the summary and section 6. |
| A4-6 | J8, J11, H19, H24 | H19 tag on J8 baseless; J11 bears against H19; H24 unexplained. | Accepted: H19 dropped from J8; H19 and H24 rows rewritten. |
| A4-7 | H8 | Deference goes against H8's "who produced it does not matter"; Schut overstated. | Accepted: H8 row "against in part"; Schut qualified; H8 removed from J7. |
| A4-8 | H3, H14, H11 | Evidence against H3 as worded softened; drafted cores against H11; imposed orders and H14. | Accepted: H3 "against as worded for exercises"; H11 and H14 rows added. |
| A4-9 | Summary 3, J3, Q161, H16 | "Computed orders needed an editor" overstates Butler. | Accepted: see A1-13. |
| A4-10 | J10, summary 10, H23 | "Decayed" not observed; Haslbeck2016 counter-evidence; endoscopy is perceptual. | Accepted: rewritten; Haslbeck2016 added as search snippet only (attack). |
| A4-11 | Population tags | Steps Method written for children. | Accepted: see A1-16. |
| A4-12 | §2 and many findings | "Even where not marked" is a blanket disclaimer; inferences presented as findings. | Accepted: the phrase is removed; each step is marked; the summary says every Archē step is our inference. |
| A4-13 | J11, summary 11, §4 | "Every craft" false for untaught learners; "no hypothesis assigns" arguable; readiness also lacks a stand-in. | Accepted: retitled "every taught craft"; the nominal hypotheses named; §4 corrected. |
| A4-14 | Q18 | Option (b) misread. | Accepted: see A1-14. |
| A4-15 | Summary unknowns | Long-run evidence exists, observational. | Accepted: now "controlled tests of unaided skill more than a week after". |
| A4-16 | §7 | Olympiad training omitted; deliberate-practice and automation reviews omitted. | Accepted: added to §7 with a follow-up. |
| A4-17 | Summary 5, J5 | "Never tested" stronger than the body. | Accepted: see A2-1. |
| A4-18 | Summary 7, J7 | "Sharply" and "did not improve" overstated. | Accepted: see A3-9. |
| A4-19 | Summary 1, J1 | Leaflets are technique inside the whole. | Accepted: see A1-1. |
| A4-20 | Tags | Tags differ across sections; no P5 row; H4 verdict wrong. | Accepted: tags aligned; P5 row added; H4 row rewritten. |
| A4-21 | H18 | The leaflet order is set by teachers; testimony only. | Accepted: H18 and J5 rewritten. |
| A4-22 | J2 Engel | Six strategy chapters, not five. | Accepted: see A1-11. |
| A4-23 | J1 sport | Figures rest on a fetch-tool summary. | Accepted: flagged beside the figures. |
| A4-24 | Q67 | "Shrinks to nothing" overstated. | Accepted: see A2-10. |
| A4-25 | J1 judo | The reason is the modern scholar's; the randori quote is from 1908. | Accepted: see A1-8. |
| A4-26 | J7, J9, Q29 | Quote unattributed; Schut's speculation presented as finding; Gajos population. | Accepted: all three corrected. |
| A4-27 | Summary 10, 12 | Abstract-only and second-hand sources not marked in the summary. | Accepted: marked. |

No objection was rejected. One was accepted in substance with a narrower change than proposed (A3-7). Several overlapped and share one correction.

### 8.3 What the attackers tried and could not break

Each attacker listed checks that held. Among them: Southwick2026's time shares, expert-group shares, per-hour coefficients and the puzzles-against-games test match the authors' files; reviews against puzzles was a tested contrast; the "3.61×" figure is a ratio of interaction terms; Lichess's motif and chapter counts; the Steps Method's lesson counts; Catrambone1998's sample sizes and the meaningless label; Morrison2020's d = .59; Schoenfeld1979's design and its probability of 1/35; Bastani2025's percentages and the hint arm's null; Gaessler2023's "about eleven Elo points"; the sign and size of Shin2021's comparison and its placebo. No search found a randomised study of learning proof with a proof assistant.

## 9. Sources and how they were read

### 9.1 The sources

"Used in" names the findings. Every source was met by an agent of this session; no claim rests on memory. "FLAGGED" marks a source that matters and could not be read in full.

| ID | Source | How read | Used in |
|---|---|---|---|
| AbadRobles2020 | Abad Robles MT and others (2020). Effects of teaching games on decision making and skill execution: a systematic review and meta-analysis. IJERPH 17(2), 505. PMC7013807 | summary only (fetch tool); download hit a captcha | J1, J4 |
| AntoniniPhilippe2020 | Antonini Philippe R and others (2020). Conservatory musicians' temporal organization and self-regulation processes in preparing for a music exam. Frontiers in Psychology 11:89 | read in part (abstract, themes on technique, recordings and feedback, discussion) | J11 |
| Bastani2025 | Bastani H, Bastani O, Sungu A, Ge H, Kabakcı Ö, Mariman R (2025). Generative AI without guardrails can harm learning: evidence from high school mathematics. PNAS 122(26), e2422633122. Europe PMC PMC12232635; correction read in full (affiliation only) | read in full (main text; SI not read) | J8 |
| Bilalic2026 | Bilalić M, Graf M, Vaci N (2026). Computers and chess masters: the role of AI in transforming elite human performance. British Journal of Psychology 117(2), 585–609. White Rose eprint 220321 | read in part (background, methods, discussion, limits) | J7 |
| Blow2011 | Kumar M (2011). IndieCade: inside Jonathan Blow's puzzle design process. Gamasutra, 8 October | read in full (a journalist's report of a talk) | J5, J6 |
| BohneKreitz2018 | Böhne S, Kreitz C (2018). Learning how to prove: from the Coq proof assistant to textbook style. ThEdu'17, EPTCS 267 | read in part (introduction, the 2016 results, the 2017 course and its exam) | J12 |
| Bottoni2025 | Bottoni ML, Cattaneo AS, Saçıkara E (2025). Teaching "Foundations of Mathematics" with the Lean theorem prover. arXiv:2501.03352 | read in part (abstract, sections 2.1, 4.1, 4.3, 4.4, 5.1–5.3) | J12 |
| BraithwaiteGoldstone | Braithwaite DW, Goldstone RL. Benefits of variation increase with preparation. Cognitive Science Society conference paper (year not printed; probably 2013) | read in full | J6, Q67 |
| Breed2024 | Breed R, Lindsay R, Kittel A, Spittle M (2024). Content and quality of comparative tactical game-centered approaches in physical education: a systematic review. Review of Educational Research | read in part (abstract, introduction, prior reviews, opening of discussion) | J1, J4 |
| Bucinca2021 | Buçinca Z, Malaya MB, Gajos KZ (2021). To trust or to think: cognitive forcing functions can reduce overreliance on AI in AI-assisted decision-making. CSCW 2021. arXiv:2102.09692 | read in part (sections 1, 3, 4, 6, 7; 5 skimmed) | J9 |
| Budzyn2025 | Budzyń K and others (2025). Endoscopist deskilling risk after exposure to artificial intelligence in colonoscopy: a multicentre, observational study. Lancet Gastroenterology and Hepatology 10(10), 896–903 (accepted manuscript) | read in full (appendix not read) | J10 |
| Burgoyne2019 | Burgoyne AP, Nye CD, Macnamara BN, Charness N, Hambrick DZ (2019). The impact of domain-specific experience on chess skill: reanalysis of a key study. American Journal of Psychology 132(1), 27–38; and its supplement | read in part (abstract, introduction, method, correlations, models, additional analyses, start of discussion; supplement tables) | J1 |
| Butler2015 | Butler E, Andersen E, Smith AM, Gulwani S, Popović Z (2015). Automatic game progression design through analysis of solution features. CHI 2015 | read in part (abstract, method sections, evaluation, comparison of progressions) | J3 |
| Carl2022 | Carl M, Lorenzen H, Schmitz M (2022). Natural language proof checking in introduction to proof classes: first experiences with Diproche. ThEdu'21, EPTCS 354 | read in part (abstract, sections 1–3, 5.1) | J12 |
| Casner2014 | Casner SM, Geven RW, Recker MP, Schooler JW (2014). The retention of manual flying skills in the automated cockpit. Human Factors 56(8), 1506–1516 | read in full | J10 |
| Catrambone1998 | Catrambone R (1998). The subgoal learning model: creating better examples so that students can solve novel problems. Journal of Experimental Psychology: General 127(4), 355–376 (third-party scan of the typeset article) | read in part (abstract, introduction, experiments 1–4 methods and results, general discussion) | J4 |
| Chaffin2004 | Chaffin R, Imreh G, Crawford M (2004). Practicing perfection: how a concert pianist prepares for a performance. Médecine des Arts 48, 33–35 (English author version) | read in full | J1 |
| Chaffin2009 | Chaffin R, Demos A, Crawford M (2009). Sources of variation in musicians' use of performance cues. 2nd International Conference on Music Communication Science | read in part (abstract, introduction, method, results) | J1 |
| Charness2005 | Charness N, Tuffiash M, Krampe R, Reingold E, Vasyukova E (2005). The role of deliberate practice in chess expertise. Applied Cognitive Psychology 19(2), 151–165 | abstract only (FLAGGED) | J1 |
| ChessSteps | Brunia R, van Wijgerden C. The Steps Method: publisher's pages (chess-steps.com, stappenmethode.nl), fetched 30 November 2026 | read in full (those pages; manuals and workbooks not seen) | J1, J2, J3, J4, J11 |
| Choi2025 | Choi S, Kang H, Kim N, Kim J (2025). How does artificial intelligence improve human decision-making? Evidence from the AI-powered Go program. Strategic Management Journal (accepted). arXiv:2310.08704 | read in part (setting, data, main results, mechanisms, age, discussion) | J7 |
| Czyz2024a | Czyż SH, Wójcik AM, Solarská P (2024). The effect of contextual interference on transfer in motor learning: a systematic review and meta-analysis. Frontiers in Psychology 15:1377122 | read in part (abstract, introduction, methods on population and expertise, subgroup results including age, discussion, quality) | Q67 |
| Czyz2024b | Czyż SH, Wójcik AM, Solarská P, Kiper P (2024). High contextual interference improves retention in motor learning. Scientific Reports 14:15974 | read in part (abstract, introduction, methods, expertise section, results including age) | Q67 |
| Daniels2022 | Daniels JS, Moreau D, Macnamara BN (2022). Learning and transfer in problem solving progressions. Journal of Intelligence 10(4), 85 | read in part (abstract, introduction, method, results 3.1, discussion) | J5, H14 |
| Davidovich2008 | Davidovich BM, Pushkar' PE, Chekanov YuV. Mathematical analysis at School 57: a four-year course. Moscow: MCCME (in Russian; year lost in extraction) | read in part (contents, preface, "How we teach", course content, comments on grade-8 leaflets) | J1, J2, J5, J11 |
| DeCree2026 | De Crée C (2026). The Kōdōkan jūdō gokyō-no-waza: its history and pedagogy. Revista de Artes Marciales Asiáticas 21(1), 1–45 | read in part (sections 4–5, 8–11, 13, summary) | J1, J2, J11 |
| Djepov2018 | Djepov S (2018). Go Studies: A History of Adventure. European Go Federation | read in part (preface, interviews, schedule and review) | J1, J7, J11 |
| Dorichenko1997 | Dorichenko SA (ed.) (1997). Special mathematics course for grade 9 in leaflets. Matematicheskoe Prosveshchenie, series 3, issue 1, 38–75 (in Russian) | read in part (introduction and the induction leaflet) | J2, J6 |
| Dratsch2023 | Dratsch T and others (2023). Automation bias in mammography: the impact of artificial intelligence BI-RADS suggestions on reader performance. Radiology 307(4), e222176; and the RSNA news release | abstract only (FLAGGED); news release read in full | J10 |
| Duke2009 | Duke RA, Simmons AL, Cash CD (2009). It's not how much; it's how: characteristics of practice behavior and retention of performance skills. Journal of Research in Music Education 56(4), 310–321 (author's copy) | read in full | J1, Q67 |
| Ellington2000 | Ellington AJ (2000). Effects of hand-held calculators on precollege students in mathematics classes: a meta-analysis. PhD dissertation, University of Tennessee (basis of the 2003 article, not read) | read in part (abstract, framework, results on operational skills and retention) | J8 |
| Engel1998 | Engel A (1998). Problem-Solving Strategies. Springer | table of contents only (Crossref chapter metadata) | J2 |
| FAA2013 | Federal Aviation Administration (2013). Safety Alert for Operators 13002: Manual flight operations | read in full | J10 |
| Fomin1996 | Fomin D, Genkin S, Itenberg I (1996). Mathematical Circles (Russian Experience). AMS; contents and foreword at cut-the-knot.org | contents and foreword read in full; chapters not opened | J2 |
| Gaessler2023 | Gaessler F, Piezunka H (2023). Training with AI: evidence from chess computers. Strategic Management Journal 44(11), 2724–2750; read as the working paper "Training with AI: competing against humans" | read in part (working paper: main effect, boundary conditions, blunders) | J7, J11 |
| Gajos2022 | Gajos KZ, Mamykina L (2022). Do people engage cognitively with AI? Impact of AI assistance on incidental learning. IUI '22. arXiv:2202.05402 | read in part (design and results of all three experiments, discussion) | J9 |
| GoSensei | Sensei's Library pages Tesuji, Tsumego, Joseki, Insei, fetched 30 November 2026 | read in part (the Tesuji page is an index; linked pages not read) | J2, J6 |
| GoWiki | Wikipedia pages Joseki, Tsumego, Go proverb, Shape (Go), fetched 30 November 2026 | read in part | J4 |
| Haslbeck2016 | Haslbeck A, Hoermann HJ (2016). Flying the needles: flight deck automation erodes fine-motor flying skills among airline pilots. Human Factors 58(4) | search snippet only (attack) (FLAGGED) | J10 |
| Hayashida2012 | Narcisse E (2012). How drawing comics helped Shigeru Miyamoto make great Mario games. Kotaku, 13 April (quoting a Gamasutra interview with Koichi Hayashida, not obtained) | read in full; Hayashida's words known only from Kotaku's quotation | J5 |
| Jacques2018 | Jacques L (2018). What is teaching with variation and is it relevant to teaching and learning mathematics in England? Proceedings of the 9th British Congress on Mathematics Education, 104–111 | read in full | J6 |
| Kazemitabaar2023 | Kazemitabaar M and others (2023). Studying the effect of AI code generators on supporting novice learners in introductory programming. CHI '23. arXiv:2302.07427 | read in part (method, evaluation results) | J8 |
| Kestin2025 | Kestin G and others (2025). Randomised trial of an AI tutor in a physics course. Scientific Reports | search snippet only (attack) (FLAGGED for field H) | J8 |
| KillionDuke2025 | Killion MF, Duke RA (2025). The central strategy of music practice: a blow-by-blow account. Journal of Expertise 8(2–3) | read in part (abstract, method, results summary, discussion) | J1 |
| Knobelsdorf2017 | Knobelsdorf M, Frede C, Böhne S, Kreitz C (2017). Theorem provers as a learning tool in theory of computation. ICER 2017 | known only from other sources' accounts (Wemmenhove2022, BohneKreitz2018) (FLAGGED) | J12 |
| Kovaldzhi2015 | Koval'dzhi AK, Kanel-Belov AYa (2015). Mathematics lessons: leaflets and dialogue. arXiv:1502.01893 (in Russian) | read in part (sections 1–4, start of 5, 6) | J4, J5, J11, Q22 |
| Kumar2023 | Kumar H, Rothschild DM, Goldstein DG, Hofman JM (2023). Math education with large language models: peril or promise? SSRN 4641653; AIED 2025 | abstract only (FLAGGED) | J9 |
| LaiMurray | Lai MY, Murray S. Teaching with procedural variation: a Chinese way of promoting deep understanding of mathematics. Author manuscript (UTS repository) | read in part (abstract, introduction, theory, first form of variation; about the first 45%) | J6 |
| Landin1997 | Landin D, Hebert EP (1997). A comparison of three practice schedules along the contextual interference continuum. Research Quarterly for Exercise and Sport 68(4), 357–361 | read in full (the two-column extraction is garbled in places; method and results re-read from a plain extraction) | Q67 |
| Lehmann2025 | Lehmann M, Cornelius PB, Sting FJ (2025). AI meets the classroom: when do large language models harm learning? arXiv:2409.09047v2 | read in part (abstract, introduction, study 1 design, studies 2 and 3) | J8 |
| Lichess | lichess-puzzler (tagger/model.py, tagger/cook.py, README) and lila (puzzleTheme.xml, PuzzleTheme.scala), fetched 30 November 2026 | read in part (model.py and theme files in full; cook.py in part) | J2, J3, J4 |
| Linehan2014 | Linehan C, Bellord G, Kirman B, Morford ZH, Roche B (2014). Learning curves: analysing pace and challenge in four successful puzzle games. CHI PLAY '14, 181–190 (author version, UCC) | read in full (by the main session and one agent); auxiliary material not obtained (FLAGGED) | J5, J11 |
| Margulieux2012 | Margulieux LE, Guzdial M, Catrambone R (2012). Subgoal-labeled instructional material improves performance and transfer in learning to develop mobile applications. ICER '12 | read in part (abstract, design, assessment, experiment 1 results, experiment 2) | J4 |
| MateosMoreno2024 | Mateos-Moreno D, Erlanson E (2024). Investigating one-to-one instrumental music lessons in relation to a training programme on Paul Harris' simultaneous learning. International Journal of Music Education 42(1), 148–160 | read in part (introduction, method, practice-map theme) | J1, J11 |
| MCCME | Golenishcheva-Kutuzova T and others. Basics of Mathematics in Problems, Part I. MCCME (English translation; partial PDF) | read in part (whole introduction and the induction leaflet) | J1, J5, J6, J11 |
| Morrison2020 | Morrison BB, Margulieux LE, Decker A (2020). The curious case of loops. Computer Science Education (accepted manuscript) | read in part (introduction, literature on subgoals, participants, results, discussion, limitations) | J4 |
| Otte2026 | Otte, Bos, Commelin, Portegies (2026). Evaluation of Waterproof in a proof course. arXiv:2606.26809 | read in part (sections 1–5; appendix B) | J12 |
| Pedersen2026 | Pedersen TA and others (2026). Learning and deskilling effects of artificial intelligence in colonoscopy among endoscopists with different levels of experience. Endoscopy 58(9), 1003–1014. PMC13552228 | read in full (supplement not read) | J10 |
| Pollock2002 | Pollock E, Chandler P, Sweller J (2002). Assimilating complex information. Learning and Instruction 12, 61–86 | search snippet only (attack); held by field A | J5 |
| RohrerHartwig2023 | Rohrer D, Hartwig MK (2023). Spaced and interleaved mathematics practice. In Overson and others (eds.), In Their Own Words. APA Division 2 | read in full | J4, Q22 |
| Schoenfeld1979 | Schoenfeld AH (1979). Explicit heuristic training as a variable in problem-solving performance. Journal for Research in Mathematics Education 10(3), 173–187 | read in full | J2, J3, J4, J11 |
| Schut2023 | Schut L, Tomašev N, McGrath T, Hassabis D, Paquet U, Kim B (2025). Bridging the human–AI knowledge gap through concept discovery and transfer in AlphaZero. PNAS 122(13), e2406675122 (PMC12002201); and arXiv:2310.16410 v1 (2023) | read in part (both versions: concept definition, teachability, human evaluation) | J2, J9 |
| Scozzi2017 | Scozzi MV, Iacovides I, Linehan C (2017). A mixed method approach for evaluating and improving the design of learning in puzzle games. CHI PLAY '17 (White Rose eprint 130552) | read in full | J5 |
| Shen2026 | Shen JH, Tamkin A (2026). How AI impacts skill formation. arXiv:2601.20245 v3 | read in part (sections 1–5, 6 opening, 7) | J8 |
| Shin2021 | Shin M, Kim J, Kim M (2021). Human learning from artificial intelligence: evidence from human Go players' decisions after AlphaGo. Proceedings of CogSci 43, 1795–1801; and its online appendix (OSF) | read in full | J7 |
| Shin2023 | Shin M, Kim J, van Opheusden B, Griffiths TL (2023). Superhuman artificial intelligence can improve human decision-making by increasing novelty. PNAS 120(12), e2214840120 (arXiv:2303.07462) | read in full (main text; SI not read) | J7 |
| Southwick2026 | Southwick DA, Harwell KW, Wright G, Olsen JA, Ogles BM (2026). Not all practice is created equal: longitudinal evidence from over 40,000 chess players. Psychological Science 37(7), 514–523; and the authors' OSF registration vkryf (supplement, deviation table, README, code, output, codebook) | article abstract only (FLAGGED: embargoed); OSF materials read in part | J1, J11 |
| Sterkowicz2013 | Sterkowicz S, Sacripanti A, Sterkowicz-Przybycień K (2013). Techniques frequently used during London Olympic judo tournaments. arXiv:1308.0716 | read in part (abstract, introduction, first results) | J2 |
| ThomaIannone2021 | Thoma A, Iannone P (2022, online 2021). Learning about proof with the theorem prover LEAN: the abundant numbers task. International Journal of Research in Undergraduate Mathematics Education 8 | read in part (context, data, findings steps 1–2, statistics, limits) | J12 |
| TranMinh2025 | Tran Minh, Gonnord, Narboux (2025). Survey of tools for teaching proof. arXiv:2505.13472 | read in part (introduction, Lurch and Diproche paragraphs) | J12 |
| Wemmenhove2022 | Wemmenhove J and others (2022). Waterproof: educational software for learning how to write mathematical proofs. arXiv:2211.13513 | read in part (abstract, section 1, excerpts of 2) | J12 |
| Wickens2013 | Wickens CD, Hutchins S, Carolan T, Cumming J (2013). Effectiveness of part-task training and increasing-difficulty training strategies: a meta-analysis approach. Human Factors 55(2), 461–470 | search snippet only (attack); held by field A (abstract only there) | J5 |

Sources met but not relied on: Gobet and Campitelli 2007 (known only from the authors' ChessBase summary); Hebert and others 1996 and Pinder and others 2011 (search snippets only); Pólya and Szegő's preface (MacTutor extract read in full; the book not opened); Wang and others 2019 (read in part; removed after objection A2-3); Sarkar and others 2017 (title page only); Zeitz's book (not obtained); Dorichenko's English week-by-week book (publisher's description only); Gu, Huang and Marton 2004 (not obtained).

### 9.2 Fetches refused or blocked

No web search was refused. Fetches blocked or failed included: Cloudflare or bot challenges at core.ac.uk, psychologicalscience.org, journals.sagepub.com, pnas.org, lichess.org blogs, newinchess.com, microsoft.com, discovery-pp.ucl.ac.uk and aut.ac.nz; HTTP 403 at escholarship.org (with a browser user agent), pure.mpg.de, research.vu.nl and SSRN; a reCAPTCHA at PMC for one article; connection resets at bura.brunel.ac.uk; web.archive.org blocked by the egress policy; the PMC full text of Southwick2026 under embargo; a GitHub API listing refused because that repository is outside this session's access; and one shell call refused by the permission check before it ran (a retry of the Sage pages with an Unpaywall query). Where a copy existed elsewhere it was used and labelled by what was actually read.

## 10. How this report was made

**Phases.** (1) The main session read the brief, the vision statement, the index, the case study's questions for field J and the scouting report's sections, smoke-tested search and PDF extraction, and pushed a plan. (2) A sweep workflow ran four agents at once, each with the ticket's added questions, the ten case-study questions and the label vocabulary: chess and Go; music, sport and judo; workers and learners beside machines; puzzle design and problem sheets. (3) The main session read Linehan2014 in full, spot-checked nine figures against the saved texts, and pushed a first draft. (4) A deep-read workflow ran three agents on blocked high-value sources and two gaps (labels in worked examples; proof assistants). (5) The draft was rewritten and pushed. (6) An attack workflow ran four fresh agents (section 8). (7) The main session answered all 92 objections and corrected the body. (8) One more agent checked that every correction marked as made appears in the body.

**Cost record.**

- Agent runs: 12 (4 sweep, 3 deep read, 4 attack, 1 re-check); at most 4 ran at once. Reviewer consultations from the main session: 2.
- Subagent tokens: about 2.9 million (sweep 1.05M, deep read 0.73M, attack 0.96M, re-check about 0.15M).
- Elapsed: about 2.6 hours, from about 22:20 UTC on 30 November to about 01:00 UTC on 1 December 2026, with no stalls.
- Models: every agent ran on the session's own model, the one the brief names for report sessions; no model was overridden and no fallback was seen. Model identifiers are kept out of pushed text by this environment's rules.
- Web searches: 86 (1 main session, 50 sweep, 23 deep read, 12 attack); none refused. Fetch failures are listed in 9.2.
- Failed agents: none. Workflow tool: worked for all three multi-agent phases (sweep wf_78c91f82-742, deep read wf_9f11fd75-d35, attack wf_e681a310-80e); none stalled for approval.

**Limits.** Every source was found by agents with a capped search budget; a wider search would surely find more. The attack was run once. The summary was rewritten after it, and the re-check covered the corrections only.
