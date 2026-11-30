<!-- STATE
Milestone: first draft from the sweep (2026-11-30, about 23:40 UTC). Session started 22:23 UTC.
Done: plan; sweep (workflow wf_25ea54d9-d5f: four strands S1-S4, all returned); draft sections 1-8 and 11 written from the sweep notes.
Running: follow-up workflow wf_87cad302-b46 (completeness critic, primary-source reader U1 for VanLehn 2011, Kulik and Fletcher 2016, Pane 2014, the Khan Academy NBER trial and Math Academy's proof exercises, and up to three critic packets).
Next: fold the follow-up results in; compile section 10 (sources) from the strand notes; push; attack by separate agents; answer every objection in section 9 and correct the body; re-check; final commit.
Scratch notes (S1-S4, U1, critic packets) live in the session scratchpad, outside the repository. A resuming session without them should keep sections 4-8 as written and rebuild section 10 from the citations in the body.
-->

# Field F report

The landscape of existing learning systems, surveyed for Archē. Ticket #19, first research wave, round one. Written on 30 November 2026 by an unattended session.

**How to read it.** Section 1 is for the owner. Section 2 gives the labels and grades. Section 3 lists the systems met, with their status. Section 4 gives the findings, LS1 to LS13, each with its grade. Section 5 answers the case study's 38 questions for field F. Section 6 gives the verdict on each hypothesis the field bears on. Section 7 names the systems the second wave should take apart. Section 8 says what was left out and proposes follow-ups. Section 9 records the attack and the answers. Section 10 lists every source and how it was read. Section 11 says how the report was made and what it cost.

## 1. Summary for the owner

**What was done.** Four agents surveyed about forty systems in four groups: adaptive and mastery systems, proof checkers for learners, concept-graph and explanation projects (alive and dead), and systems for long retention and for adults studying alone or part-time. Most evidence is makers' accounts and system documents. Controlled studies exist only for school and college problem solving. No study of any system used the fixed audience, and none tested proof learning at scale or beyond a term.

**Findings, what each means, and confidence.**

1. *Math Academy's principles are school-mathematics findings plus unevaluated engineering; its proof courses are thin and do not judge written proofs* (LS1; H16). Borrow its mechanisms as designs to test, not as evidence. Medium-high.
2. *Implicit review through later work is untested, and its maker says it often fails in proof-based mathematics* (LS2; H23, Q78). Schedule explicit review of proofs; treat implicit credit as a hypothesis. Medium.
3. *Mastery locks raise scores on a course's own tests by about half a standard deviation, barely on standardized tests; much of the gain may be frequent testing with feedback; self-pacing costs completion* (LS3; H15, H13). The evidence favours frequent checked work, not the lock as such. Medium for undergraduates.
4. *Working systems lock in three ways, and one formal-library tool already runs H15's two clauses* (LS4; H14, H15, Q37, Q38). Lean blueprints separate what a statement uses from what its proof uses and record work done "above" unfinished lemmas. A design to copy; no learner data. Medium as design.
5. *Computer tutoring gains shrink at scale, on standardized tests and over a year* (LS5; H16, H20). Expect small effects. Medium.
6. *Proof checkers check validity, not understanding; none recognises a technique or shows other approaches* (LS6; H20, P8). H20's middle clauses have no precedent. A formal pass overstated paper ability. Medium.
7. *Community-written explanation and technique sites stopped because almost nobody wrote* (LS7; H3, H5, H8, P3, P9). Authoring supply, not the idea, is the binding risk. Medium-high.
8. *Designs for many proofs, many forms and reasons on edges exist and run at scale as references, untested with learners* (LS8; H5, H6, P6). Copy the conventions. Medium as design.
9. *Unit grain is set by pass rates or editors, never by a rule; techniques were units only twice* (LS9; H3, H4, P5, Q18). Low.
10. *Spaced repetition kept conceptual prompts for self-directed adults; for proofs only practitioners' accounts exist* (LS10; H23, P3). Low for proofs.
11. *Adults studying alone or part-time mostly stop; self-placement is ignored* (LS11; H13, H22). Low for the fixed audience.
12. *Programmes where learners find theorems rely on a teacher who tunes the lemmas and judges the proofs* (LS12; H18, Q130). Low.
13. *No system was independently evaluated over years, on proofs or on this audience* (LS13).

**What stays unknown.** Whether any system's mechanisms work for proofs; whether locks help self-directed adults; what implicit review protects; why Metacademy stopped; how Math Academy's proof items are answered (one learner's 2024 account only).

**Ideas not considered before.** Lean blueprints' status lattice as a learner profile. A learner-chosen lock strength, as the Lean game offers. "Prove or disprove and salvage if possible" items that hide a statement's truth (H18). Hints computed before any learner acts from pooled learner logs (P3). Arbital's rules for admitting a second explanation.

## 2. Labels and grading

- **H1–H27** are the hypotheses of the vision statement. **P1–P9** are its nine unruled proposals, numbered as in the case study (its section 1.2): P1 no points or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made; P4 three content states; P5 a unit is one thing of one kind, with explanations, examples and exercises attached and the lesson computed; P6 every connection carries a checkable reason; P7 estimated hours stay out of the daily view; P8 alternative formal proofs in Archē's own Lean project; P9 gaps on routes set the build order.
- **LS1–LS13** are this report's findings ("learning systems"; the letters avoid a clash with the case study's F1–F13). **Q04, Q18, …** are the case study's questions (its section 5). **G6, A12, B16, …** are findings of the merged reports on fields G, A and B.
- **Kind of evidence:** controlled study (an experiment with a comparison group; "meta-analysis" when many are pooled; "quasi-experiment" when groups were not randomised), observation (no manipulation; "documents read, no people studied" for system documentation, code and data), expert testimony (a maker's or practitioner's account, a narrative review), our own inference.
- **Who was studied:** school pupils, undergraduates, mathematicians, or "other:" with the exact population. The fixed audience, adults who study proof-based mathematics for years for its own sake, was studied by no source found. Every step from a source to Archē is our own inference, even where it is not marked.
- **Makers.** A system's maker reporting on its own system is expert testimony, even when figures are given, unless the source reports a controlled comparison; then it is a controlled study "by the maker".
- **"Failed" or "stopped"** means stopped being built or used. It never means taught badly unless a source says so.
- **How a source was read** (section 10): read in full; read in part (which parts); abstract only; search snippet only; summary only (fetch tool); known only from another source's account; not read. "Read" means an agent downloaded the file and read the extracted text. Labels were never raised after the fact.
- **Effect sizes.** *d* or *g* is the difference between two groups in standard deviations of the test score: about 0.2 is small, 0.5 medium, 0.8 large. *k* is the number of studies or comparisons pooled. A percentile-point gain is the move of the median learner along the comparison group's distribution.

## 3. The systems met

| Group | System | What it is | Status (30 November 2026) | Best evidence on learning |
|---|---|---|---|---|
| Adaptive, mastery | Math Academy | Prerequisite graph of thousands of topics, school to early university; hard gating, implicit review | alive | maker's account only |
| | ALEKS | Knowledge-space placement and practice, school and college | alive | two meta-analyses (abstracts); field G for mechanics |
| | Khan Academy | Skills with mastery levels, school | alive | maker-linked correlational studies; one RCT known through the maker |
| | Cognitive Tutor / MATHia | Step-level algebra tutor | alive | independent randomised trial (abstract) |
| | ASSISTments | Homework with immediate feedback | alive | independent randomised trial (read in full) |
| | Alcumus (Art of Problem Solving) | Free problem practice with a rating per topic | alive | none |
| | Knewton | Adaptive engine for publishers | sold 2019 for under $17 million | none found |
| | Squirrel AI | "Knowledge points" for school mathematics | alive in 2019 sources | maker's four-day studies |
| | Keller's Personalized System of Instruction (PSI) and Bloom's Learning for Mastery (LFM) | Unit-by-unit mastery courses, 1960s on | faded; still run in places | meta-analyses of controlled studies |
| | Computer tutoring in general | — | — | meta-analyses (mostly abstracts) |
| Proof checkers | Lean game server and the Natural Number Game | Levels of Lean proofs with an inventory of moves | alive | none published |
| | The Mechanics of Proof (Macbeth) | Lean-based introductory proof course | stable | none |
| | Waterproof | Coq-based checker with proof-layout rules | alive | quasi-experiment (read in full) |
| | Verbose Lean | Lean with controlled natural language, per-course configuration | alive | teachers' reports |
| | Diproche | Controlled German checked by a prover; diagnoses typical mistakes | papers to 2023 | survey of one course (read in full) |
| | D∃∀duction, Lurch, ProofWeb, ProofBuddy, Hazel Prover | Click or text proof tools | Lurch desktop defunct, web live; ProofWeb unreachable | makers' surveys |
| | Edukera | Closed natural-deduction web app | development stopped (2018 or 2020) | teachers' reports |
| | Deep Thought and the Hint Factory | Logic proof tutor; hints from pooled learner logs | research platform | quasi-experiments |
| | Advanced Geometry Tutor; Carnegie Proof Tutor | Geometry and logic proof tutors | research prototypes | small randomised and matched studies |
| Graphs, explanations, techniques | Arbital | Many explanations ("lenses") per concept, requisite paths | dead (2018); content on LessWrong | none |
| | Metacademy | Machine-learning concept graph with reasons on edges | stalled about 2015; offline | none |
| | The Tricki | Wiki of mathematical techniques | static since about 2010 | none |
| | ProofWiki | One result per page, many proofs per theorem | alive (30,536 proofs) | none (a reference library) |
| | Lean blueprints | Dependency graphs for formalisation projects | alive | none for learners |
| | TheoremDep | Graph of theorems and their lemmas | alive, one maintainer | none |
| | Khan Academy knowledge map | Zoomable graph of skills | removed | none |
| | Brilliant | Problem-first interactive courses | alive | one weak quasi-experiment |
| | Gowers' database of motivated proofs | Announced 2026 | prototype | none |
| Retention, adults alone | Anki, SuperMemo, FSRS | Spaced-repetition flashcards; open scheduler and benchmark | alive | practitioners' accounts; recall benchmark |
| | Quantum Country (mnemonic medium) | Essay with embedded review prompts | alive | makers' logs |
| | Duolingo | Language drills; per-word forgetting model | alive | maker's randomised trials on engagement |
| | Open online courses (HarvardX, MITx; a proof MOOC) | — | providers pivoted | logs |
| | The Open University | Part-time distance degrees | alive | staff's own studies |
| Learners find theorems | Moore method and inquiry-based courses | Students prove a supplied sequence of statements | alive as a tradition | practitioners' accounts; field B for outcomes |
| | Ross Program, PROMYS | Summer problem-set programmes | alive | none read |
| | Moscow problem sheets (listki) | Sheets solved alone and defended one to one | alive | scouting report, read in part |

## 4. Findings

Each finding says what was found, its grade, the hypotheses it bears on and in which direction, what it means for Archē, and the confidence held.

### LS1. Math Academy's principles rest on school-mathematics and laboratory evidence plus mechanisms its maker calls unstudied; its proof courses are thin and do not judge written proofs

**Found.** The maker's book, *The Math Academy Way* (working draft of 13 August 2026), states twelve principles, each with the evidence it cites. Mastery learning cites Bloom and the 1990 mastery meta-analysis (LS3). Spacing and interleaving cite classroom studies of procedural school mathematics. Automaticity and non-interference cite arithmetic facts, word lists, chess and writing. None of the cited evidence concerns proofs, and none concerns adults who direct their own study for years. Two mechanisms are the system's own: fractional implicit repetition (FIRe), which credits a simple topic when an advanced topic that "encompasses" it is practised, is called the "world's first" (pp. 257–258), and targeted remediation at its grain "has not been studied in academic literature" (p. 300). The headline "4x faster" is arithmetic: about 6,000 XP (one XP is calibrated to one focused minute) for AP Calculus BC set against an estimated 24,000 classroom and homework minutes (pp. 49–50). It is not a measured outcome. The book cites no independent evaluation. Two web searches, ERIC and OpenAlex found none.

On proofs: the book (its proof answers are dated August 2025) names Methods of Proof and Discrete Mathematics as the only proof-based courses, and the stated policy is "procedural fluency first and cover full proofs/derivations second, usually in a later course" (pp. 453–454). On 30 November 2026 the site lists Abstract Algebra as "under construction" and publishes a Real Analysis outline of 100 topics that is not on the course list. Methods of Proof has 135 topics and cuts proof material by technique crossed with domain ("Proving Parity by Contrapositive", "Proving Irrationality by Contradiction"). Neither the book nor the site says how a proof is entered or checked. One adult learner's public working notes (2024) report that the diagnostic was "almost entirely multiple choice", that proof lessons are "rote templates" with menus, and that "at no point do I need to decide what proof strategy to use—which is the skill I really need!" The same learner found explanations to be "things-to-be-learned, rather than things-to-be-understood".

[expert testimony (maker) and observation (documents read, no people studied); one self-directed adult's account (observation and testimony); other: Math Academy users, children and adults, no study population; H16 against as stated (the principles carry no evidence about proofs or about this audience) and sharpens (they are designs to test); H12 sharpens; H3 and H20 sharpen (strategy choice untrained; written proofs unjudged); P5: Math Academy fuses technique and domain into one topic; sources: MAW, MAsite, Matuschak2024]

**For Archē.** H16 names Math Academy's principles as a basis for paths. The principles that do have evidence (spacing, retrieval, interleaving, worked examples, mastery) are field A's and the exercises report's, and should be taken from there with their limits. What Math Academy adds is engineering: a graph with weighted "encompassing" edges, a placement that infers along the graph, and a review scheduler. Those are worth studying as designs (section 7), not as evidence. No working system yet teaches proof-based mathematics past an introductory course by Math Academy's method.

**Confidence.** Medium-high that the book cites no evidence about proofs or self-directed adults, and that no independent evaluation was found. Low on how proof items work now: one learner, 2024.

### LS2. Implicit review through later work is untested; its main precedent's maker says it often fails in proof-based mathematics; every system with retention data schedules review explicitly

**Found.** Math Academy is the only working system found that leans on implicit review: a review is scheduled only where no later task covers the topic. Its maker writes that proof-based mathematics shows "non-encompassed" prerequisites "very frequently": using eigenvalues in a proof gives no practice computing them (p. 413). The system switches implicit credit off where a learner is slow on a topic and forces explicit review, because "weaker students often have trouble absorbing implicit repetitions on difficult topics" (pp. 263–264). Topics more than a few courses back fall under a "mastery floor" and are not reviewed (pp. 369, 411). The book gives two figures for review load that do not agree: "roughly only one explicit review per topic on average" (p. 384) and "a couple reviews per lesson on average" (p. 406). The adult learner of LS1 found the review "too conservative" for his forgetting and kept his own flashcards. Field G found the one controlled analysis of implicit protection (in ALEKS) only as an abstract by the makers (G10).

Every other system found that measures retention schedules review explicitly: Anki, SuperMemo, Quantum Country, Duolingo, ALEKS (G10). The programmes that teach proof by problem sequence (Moore, Ross, PROMYS, the Moscow sheets) describe no review at all; their later checks are examinations. Nothing read measures protection through later work. Quantum Country's makers only conjecture that overlapping cards protected the cards whose review they delayed.

Two systems fold review into ordinary work. Math Academy treats system-chosen reviews and timed cumulative quizzes, set so that "the student is expected to score about 80%", as ordinary tasks. Duolingo in 2022 replaced learner-chosen skills, each with a visible decaying strength meter, by one path in which "practice is built into your path". Before that its makers reported that learners practised "just to keep the tree gold", in sessions that "did not review what they thought they needed most". Neither change has published outcome data.

[expert testimony (makers); observation (makers' logs); one learner's account; other: Math Academy users; other: Duolingo language learners; other: self-selected adult readers (Quantum Country); H23 sharpens (explicit review has support for recall of short prompts; nothing concerns proofs); Q78 option (b), implicit protection alone, has no support and its main precedent's maker warns against it for proofs; P2 sharpens (working systems call system-chosen reviews ordinary work); P1 and P7 sharpen (a visible decay display steered practice toward the display); sources: MAW, Matuschak2024, TTFT2019, MatuschakCausal, Settles2016, DuoPath2022, G10]

**For Archē.** Protecting proofs from un-learning (H23) cannot rest on later work alone. Schedule explicit review of proofs and techniques; count later work as evidence only where it demonstrably used the unit, and measure whether it protects (a prototype question). If reviews are folded into the ordinary sequence, as Duolingo and Math Academy do, P2 holds in form; whether learners then treat them as examinations is untested. Showing the learner a decaying meter changed what Duolingo's learners practised; keep any decay estimate out of view or test it first.

**Confidence.** Medium that implicit protection is untested and warned against for proofs. Low on anything measured for proofs.

### LS3. Mastery locks raised scores on a course's own tests by about half a standard deviation and barely on standardized tests; much of the gain may be frequent testing with feedback; self-pacing lowered completion

**Found.** Across 103 controlled studies, mastery programmes raised final examination scores by 0.52 standard deviations (Kulik, Kulik and Bangert-Drowns 1990). Keller's Personalized System of Instruction (PSI: self-paced, a unit opens only after the last is mastered, retakes allowed) gave 0.48 over 67 studies, all in colleges; Bloom's Learning for Mastery (LFM: teacher-paced, with corrective work) 0.59 over 36. In mathematics the effects were 0.44 (PSI, 14 studies) and 0.50 (LFM, 11). The effect sat on locally made tests: on standardized tests PSI gave 0.33 (9 studies) and LFM 0.10 (2), and in four studies with both kinds of test the standardized effects were 0.04, 0.09, 0.07 and −0.05. Where control groups got the same number of quizzes or the same feedback, PSI's effect fell to 0.22 (6 and 5 studies); LFM's did not fall (0.68, 0.51). Teacher-paced programmes did better than self-paced ones. Mastery groups spent a median 4% more time (8 studies). In a separate review restricted to group-based school programmes of four weeks or more, Slavin (1987) found a median effect of +0.04 on standardized tests and none at retention, and argued that mastery "trades coverage for mastery".

Completion: in 23 of 32 PSI studies fewer students completed the mastery course than the conventional one (mean effect −0.14). The exam gains did not depend on completion, so they are not an artefact of weaker students withdrawing. A practitioner names "procrastination" tied to self-pacing, added module deadlines, and reports a common complaint that learning small isolated bits "inhibits the synthesis of information", which he thinks may be felt rather than real.

[controlled studies (meta-analysis; best-evidence synthesis) and expert testimony (practitioner); undergraduates (all PSI studies), school pupils (about half the LFM studies; all of Slavin's); H15 sharpens (the evidence does not separate the lock from frequent checked work); H13 and H19 sharpen (self-pacing has a known completion cost); H22 sharpens (a system's own tests overstate); sources: KKB1990, Slavin1987, Price2000; KKC1979 abstract only]

**For Archē.** The best-tested form of "a theorem unlocks only when its prerequisites are held" is PSI, and what it shows is that demonstrating each unit with feedback helps, mainly on the course's own measures. Whether forbidding the next unit adds anything beyond the demonstration is not settled, and the evidence comes from fixed courses the learner did not choose. Self-paced study without deadlines lost learners. For Q38 this favours making frequent checked work the default and keeping the question of hard locks open for a prototype. Judge any gain on measures the system did not write (H22).

**Confidence.** Medium for undergraduates on problem-solving courses; low for proofs and for self-chosen study.

### LS4. Working systems lock in three ways; Lean blueprints already run H15's two clauses and record work done above unfinished lemmas; no study compares the designs

**Found.** Three designs are in use.

1. *Forbid.* Math Academy serves lessons only on a learner's frontier, lets learners neither choose tasks freely nor edit the profile ("Learners have a tendency to massively overestimate self-reported knowledge", p. 463), and lets a prerequisite's lesson be opened "in reference mode" (p. 447). PSI and the Moscow sheets open the next required unit only when the last is closed; optional sheets are free.
2. *Lock the tools, not the door.* The Lean game server lets the learner choose among three rule sets. "Regular" (the default) locks levels and the tactics and theorems a proof may use. "Relaxed" opens every level but still accepts only unlocked tools inside a proof, and a learner can unlock an item by hand. "None" locks nothing. Locked items stay visible, greyed, with their documentation open (source code read).
3. *No lock, status recorded.* Lean blueprints (dependency graphs for formalisation projects) record what each statement uses separately from what its proof uses. "Can prove" means the statement and the *statements* of all prerequisites are formalised: cited lemmas are needed only as statements. A node whose own proof is done while its ancestors are not is "locally complete"; "fully proved" is the recursive closure. Nothing is gated; Tao reports that "it is not necessary to wait for earlier stages… to be fully formalized to start working on later stages", and that with a careful blueprint major rework did not occur. Arbital, Metacademy, the Tricki, Anki, Alcumus and Quantum Country lock nothing either.

Large systems have narrowed choice: Duolingo moved to one path in 2022; Khan Academy removed its zoomable knowledge map after introducing course mastery, giving maintenance and speed as reasons (staff reply, search snippet only). Math Academy shows a predicted completion date with "what-if" paces; Metacademy showed estimated hours per concept. No study compares any two of these designs, for any population.

[observation (documents and code read, no people studied); expert testimony (makers; mathematicians for blueprints); H15 sharpens (blueprints give an exact, working reading of both clauses: statement-uses and proof-uses, local and recursive); H14 sharpens; Q38 has three working answers and no outcome evidence; P7 against in practice (two systems show hours) but untested; P4 sharpens (blueprints use eight states); sources: MAW, MAsite, lean4game-docs, Leanblueprint, TaoPFR, KhanKMap (snippet), DuoPath2022, MetaApp]

**For Archē.** Two designs here could be lifted almost whole. Blueprint statuses map onto H15: "statement intelligible" is the blueprint's "can state"; "a proof within reach" with cited lemmas held as statements is "can prove"; work on a unit whose prerequisites are not yet held can be recorded as "locally held" and promoted when they are. The Lean game's lock on tools rather than on access lets a learner open any theorem while the checker still refuses moves not yet learned. Which is better for this audience is a prototype question.

**Confidence.** High that these designs exist and work as described in their documents. None has learner evidence.

### LS5. Computer tutoring helped in controlled studies, but effects shrink at scale, on standardized tests and over a school year; all of it is problem solving with known answers

**Found.** In VanLehn's 2011 review, tutoring that responds at each step of a solution came close to human tutoring (0.76 and 0.79 against no tutoring, by the paper's abstract); finer "substep" tutoring (0.40) and answer-only feedback (0.31) were weaker, by the author's own slides, and the human figure rests on 10 comparisons. [Figures to be checked against the primary paper by a follow-up reader; see section 11.] Kulik and Fletcher (2016) found a median 0.66 over 50 evaluations, depending "to a great extent" on whether tests were local or standardized. For college students intelligent tutors gave g = 0.32 to 0.37, smaller in recent studies; for school mathematics, g = 0.01 to 0.09, smaller for use over a school year or longer (Steenbergen-Hu and Cooper). At scale: Cognitive Tutor Algebra I had no effect in its first year and about eight percentile points in its second, in high schools only (independent randomised trial, abstract). ASSISTments gave g = 0.18 on an end-of-year standardized test, 0.29 for lower prior achievers (independent randomised trial, read in full); there teachers, not the system, chose the work. ALEKS was "as good, but not better than" classroom teaching (g = 0.05 over 33 studies) and helped as a supplement (g = 0.43). Khan Academy's studies are correlational (0.031 SD for about 11 minutes a week); one randomised trial is known only through the maker's account (about 0.06 SD over two years).

[controlled studies (meta-analyses and randomised trials; mostly abstracts; one trial read in full); school pupils; undergraduates; H16 against strong claims for adaptive systems; H20 sharpens (step-level feedback is what pays, and needs known steps); H22 sharpens (effects on a system's own measures overstate); Q109 sharpens; sources: VanLehn2011, VanLehnICCE, KulikFletcher2016, SHC2013, SHC2014, Pane2014, Roschelle2016, Fang2019, Sun2021, KA2024, Eames2025, Khan2026]

**For Archē.** Expect small effects from software alone, and measure them on tasks the system did not set. The tutors that came close to human tutors knew every expected step; a proof checker that accepts or rejects a finished proof is a different kind of thing (LS6), and nothing here measures it.

**Confidence.** Medium on the direction (effects shrink with scale and stricter measures). Low on exact sizes, most read as abstracts.

### LS6. Proof checkers for learners check validity and sometimes layout; none recognises a technique, shows other approaches or tracks what a learner leans on; a formal pass overstated ability on paper

**Found.** Every proof tool read checks validity in a narrow domain; Waterproof, Verbose Lean and Diproche also enforce layout rules (signposts, "take" against "assume", no contradiction to prove a negation). None shows several proofs of a theorem, names the technique a learner used, or notices what a learner relies on. They split two ways: some fix the route (the Advanced Geometry Tutor allows only postulates that belong to a correct proof); others accept any valid proof but steer toward one (Lean game hints follow one authored sample proof; Deep Thought's Hint Factory points to the best-valued path in pooled student logs; the Carnegie Proof Tutor computes a proof from any goal). One search found no work that recognises a technique in a learner's proof. Diproche, which diagnoses typical mistake patterns, is the nearest relative.

On effect: at Orsay in 2022, 68% got Lean to accept a proof and 58% earned at least 75% of the paper marks for the same proof; at Strasbourg students completed Edukera exercises but could not always reproduce them on paper; at the Sorbonne the move from a D∃∀duction proof to a written one was "not at all automatic" (teachers' reports). In a Waterproof quasi-experiment at Utrecht (80 consenting students: 16 active users, 18 inactive, 46 controls), the number of exercises done did not significantly predict the quiz grade (p = 0.101), active users wrote more explicit steps, and use collapsed when exercises stopped being supplied; the authors call the results "suggestive rather than causal". In a Diproche course (228 participants, 127 questionnaire responses), 19% could identify errors from its messages and 33% could use its feedback. Automation invited guessing: agreement that a proof could be done "by experimental clicking… without thinking" fell from 3.2 to 1.6 in Lurch after automation was removed; in Hazel Prover "clicking randomly" fell from 48% to 15% after a redesign. The Hint Factory built hints offline from all earlier students' logged steps; hints raised completion of later levels (attempted level 3: 89% against 64%), and whole-course post-test gains did not differ significantly. The one randomised study of which strategy to teach first found forward chaining beat backward chaining for geometry proof-writing (effect 0.93; 52 paid adult volunteers).

Teaching systems wrap or replace the reference library: the Natural Number Game defines its own natural numbers; Waterproof uses a custom library and reports that bridging library definitions to course definitions is costly and confusing; Verbose Lean overrides Mathlib notation; Macbeth reconfigures Mathlib tactics. Edukera, closed source, with proofs "not verified by Coq" and no way for teachers to add exercises, is the one that stopped; no reason was found.

[observation (documents and code read); expert testimony and observation by teachers who were the makers; quasi-experiments and small randomised studies; undergraduates; other: first-semester trainee teachers (Diproche); other: 52 paid adult volunteers (geometry); H20 against for "recognises its techniques and shows other approaches" (no precedent) and sharpens for "checks it" (a check is not understanding); P8 supports (teaching systems build their own library layer); H11 sharpens (a Mathlib-first fallback fixes forms that courses must bridge); P3 sharpens (hints can be computed before learners act, from pooled logs); H10 weak support (the closed, unverified tool stopped; our inference from one case); sources: Survey2025, KLM22, Otte2026, Wemmenhove2024, CLS22, Massot2024, CM13, Keenan2026, Stamper_diss, AGT05, ScheinesSieg, lean4game-docs, NNG4, Macbeth]

**For Archē.** H20's first clause ("checks it") has working precedents in narrow domains, with a warning: a formal pass is not evidence that the learner can write the proof on paper, so "held" should not be inferred from it alone. Its middle clauses ("recognises its techniques and shows other approaches", "notices what the learner leans on") have no precedent anywhere; they are research, not engineering. Automation inside a checker must be tuned so that it does not do the step the learner is meant to learn.

**Confidence.** Medium. Most outcome data are small, self-selected or reported by makers.

### LS7. Community-written explanation and technique sites stopped because readers came and writers did not; the one gap-driven build that finished had a single target and a committed team

**Found.** Arbital set out to give each concept several explanations at different levels and to compute a reading path for each reader. At its height it had "about a dozen regular users who would come and write a few pages every week" and "around 50–200" readers a day. Its maker writes that "everyone wanted to read intuitive math explanations, but almost nobody would actually spend the time creating them", and that "writing modular explanations is very hard. Doubly so, when you also want to string those explanations together to form a coherent sequence". The path feature was iterated on about 30 pages and never tested at scale, and the maker could not tell whether the flagship guide's success came from the format or from its author. The explanation effort was abandoned in 2016 and the company shut in 2018.

The Tricki, a wiki of mathematical techniques, has 305 articles; 297 were created in 2008 and 2009 and 8 in the eleven years after (our count from its article list). Gowers (2010): "since writing a good Tricki article takes a bit of work, the motivation to do it has to be particularly high. And it seems that it is not high enough." Kowalski said writing one article "was more like writing a short survey paper". Gowers found good examples hard to produce, and "this article needs more examples" notes drew none. Its skeleton of dead links, laid down "to try to map out a structure", was not filled; Gowers' theory is that people finish what is "well over 50% done". Metacademy, a concept graph for machine learning, stalled after 2015 with no stated reason; its site was unreachable on 30 November 2026.

By contrast, the formalisation of the PFR conjecture, driven by one blueprint toward one target, went from start to a fully green graph in about three weeks (November to December 2023) with a team of committed mathematicians.

[expert testimony (makers; mathematicians); observation (our counts of creation dates); no learners studied; H3 sharpens (a technique catalogue was valued; its writers did not come); H5 and H8 sharpen (explanations are the scarce input); P3 supports by our inference (machine authoring removes the binding constraint, if quality holds); P9 sharpens (gap-driven building worked with one target and assigned authors; a volunteer-facing skeleton did not); sources: Andreev2018, ArbitalLens, LWImport2025, Gowers2009, Gowers2010, TrickiList, MetaApp, TaoPFR]

**For Archē.** H3, H5 and H8 ask for many explanations and many technique units. The two projects that tried this with volunteers stopped for want of writers, and the costliest kind was the technique article with good examples. If Archē's library is written by machine and checked (P3, H10), this risk moves from supply to quality. Gap-driven building (P9) has one working precedent, and it had a fixed target and people assigned to fill gaps.

**Confidence.** Medium-high that supply was the binding constraint, by the makers' own accounts. Low on what would have happened with paid or machine authors.

### LS8. Conventions for many proofs, many forms, reasons on edges and several explanations exist and run at scale as references; none was tested with learners

**Found.** ProofWiki holds 30,536 proofs. Each proof of a theorem is its own referenceable subpage, so that proofs of equivalences avoid circularity; some proofs are grouped by approach under headings ("Real Numbers are Uncountably Infinite" lists seven proofs). A named family is one page with a subpage per form ("Heine–Borel Theorem": five forms), and links go to the family unless a specific form is needed. A property of an example is its own theorem page ("Sorgenfrey Line is Lindelöf"). No rule says which proof comes first.

Arbital wrote the most explicit rules for multiple explanations. Each page has a primary lens "aimed at the audience most likely to be viewing it", which must "link to, explain, or summarize" what the other lenses hold, "so that a reader can find all of Arbital's information without exploring lenses in an undirected way". A new lens is admitted for a different audience or prerequisites, a strictly better version (which can become primary by readers' likes), a terser technical version, or examples and exercises; it is refused for disagreement or a marginal improvement.

Metacademy is the only built concept graph found with reasons on its edges: 797 of 985 (81%) carry one; a reason was optional "if not readily obvious" in its flat files and required in its later database. Its edges can link a specific learning goal of one concept to a goal of another, 67 edges require only a reduced "shortcut" version of a concept, and 140 of 1,038 pointers to outside readings carry their own extra prerequisites. Its estimated hours per concept were fitted, with no learner data, from the length of the assigned readings, and were shown to learners.

[observation (documents, code and data read and counted by us; no people studied); expert testimony (makers); H5 supports as design (each explanation can carry its own prerequisites); H6 supports weakly (grouping by approach); P6 supports as feasible at about a thousand edges; P5 supports as design (Arbital's lenses are units with attachments); P7 sharpens (hours from reading length, shown in view); sources: ProofWiki pages, ArbitalLens, MetaContent, MetaApp]

**For Archē.** H5, H6 and P6 are buildable: the conventions exist and run. Arbital's admission rules are a ready answer to Q60's "what admits a new explanation". ProofWiki's family pages answer Q50. What none shows is that learners benefit.

**Confidence.** High that the conventions exist; none on learning effect.

### LS9. Unit grain was set by pass rates, citation or editors, never by an argued rule; techniques were units in only two systems, and logical moves are a tool's vocabulary, not content

**Found.** Math Academy sets a topic's size by cognitive load and pass rates and splits topics that too many fail (p. 305); in its Real Analysis outline a topic is roughly one statement ("Arbitrary Unions of Open Sets", "The Heine–Borel Theorem"), some routine proofs are bundled ("Proving the Rules of Differentiation"), and pathological examples are topics ("Thomae's Function"). For the same school content, systems report from about 1,000 items (ALEKS) to "over 10,000" knowledge points (Squirrel AI; the article later corrected the figure downward). ProofWiki makes every cited fact a page; TheoremDep makes a node exactly when it is used as a lemma; blueprint authors choose by formalisation task.

Techniques were units twice. The Tricki made the technique article the unit, admitting "techniques and proofs that carry some kind of general moral", with a template of quick description, prerequisites, examples and discussion, navigable by kind of problem (LS7 for its fate). Math Academy's Methods of Proof makes each named technique a topic, repeated per domain. In every proof checker read, the logical moves are the tool's vocabulary (tactics in an inventory, buttons, controlled-language phrases), and trivial algebraic and set facts are absorbed by automation that each teacher tunes; makers call that boundary "extremely vague" and "often inconsistent". Verbose Lean distinguishes "safe reversible" steps from "risky irreversible" ones, a candidate rule for which moves need teaching.

[observation (documents read, no people studied); expert testimony (makers); our own inference across systems; H4 sharpens; H3 sharpens (no system holds domain techniques such as a finite-subcover argument as units with practice); P5 sharpens; Q04, Q05, Q18; sources: MAW, MAsite, MITTR2019, ProofWiki pages, TheoremDep, Gowers2009, TrickiPages, Massot2024, Wemmenhove2024, Macbeth]

**For Archē.** The landscape gives no rule for Q04 or Q18; the decision stays the owner's or a prototype's. Two observations help. Grain tuned to where learners fail is what working systems converged on. And the residue below the units (logic, set algebra) has been handled everywhere as tool vocabulary plus automation, which is a working answer to Q05's option (c).

**Confidence.** Low as guidance; high that no system states an argued rule.

### LS10. Spaced repetition kept expert-written conceptual prompts for self-directed adults; for proofs there are only practitioners' accounts, which say the cards must be one's own and that whole proofs are costly to keep

**Found.** Quantum Country embeds 112 expert-written prompts in a four-hour essay on quantum computing and reviews them at growing intervals in separate emailed sessions. After six repetitions readers averaged about 54 days of demonstrated retention per prompt, at about 95 minutes of total review; 195 users reached one month on at least 80% of prompts (no denominator given). In an informal test, delaying review of 8 prompts by two weeks left the delayed group at 87% (from 91%, 25 users) and the regular group at 96% (from 89%, 16 users); how users were assigned is not stated. The makers flag their figures as correlational and possibly selected.

A mathematician-physicist turned one theorem into "dozens" of his own cards over "a few hours": atomic restatements, a one-sentence core reason, failure cases and generalisations. He holds that "making Anki cards is an act of understanding in itself. To use someone else's cards is to forgo much of that understanding", and that his proof cards would be illegible to anyone else. Afterwards he found "perhaps half a dozen" other proofs, which he did not record and mostly forgot. Less experienced practitioners keep definitions, statements, examples and counterexamples and avoid whole proofs. SuperMemo's maker: "Do not learn if you do not understand". In the open benchmark of Anki's scheduler, a zero-parameter moving average of a learner's own recent outcomes nearly matched the best fitted scheduler at predicting recall (log loss 0.3369 against 0.3401); per-user fitting beat pooled defaults but rests on about 35,000 evaluated reviews per user (our arithmetic: 349,923,850 over 9,999 users).

[observation (makers' logs; benchmark on logged reviews) and expert testimony (makers and practitioners); other: self-selected adult readers of a free online essay; other: self-directed adults (a former theoretical physicist, a mathematics graduate student, a mathematics undergraduate); other: Anki users, card content unknown; H23 supports for recall of conceptual prompts, silent on proofs; H22 sharpens (a learner's own recent success rate carries most of the signal); P3 sharpens (the evidence concerns which human writes the prompts, not machine authoring; for deep material the practitioner says the writing is the learning); H5 and H18 sharpen (rediscovered proofs were lost unrecorded); Q109 sharpens; sources: TTFT2019, MatuschakDetailed, MatuschakCausal, Nielsen2018, Nielsen2019, Smith2011, Pomeranz2025, Wozniak1999, FSRSBench]

**For Archē.** Author-written review prompts can hold conceptual material for adults who chose to read; nothing shows they hold proofs. The practitioners' view that making the cards is where understanding lies is a direct challenge to prompts written once by the library (P3) for deep material, and a reason to let learners write and keep their own (Q148). A learner's own recent record predicts recall nearly as well as a fitted model, which suits a small population (Q109).

**Confidence.** Medium for conceptual prompts in this population; low for proofs.

### LS11. Adults studying alone or part-time mostly stop; self-placement was ignored; peer judges were taken in by bluffed proofs

**Found.** Of 5.63 million HarvardX and MITx learners, 52% of registrants never entered the course; second-year return fell from 38% to 7% across cohorts; completion, including for those who intended to complete, "has not improved over 6 years". A proof-based open course (Introduction to Mathematical Thinking, 2013) had 27,930 enrolled, about 4,000 active in the final week and 870 sitting the exam. Its final exam was peer-graded; one participant reported that peer graders were "taken in" by his superficially solid bluffed proofs. At the Open University, about 60% of starters complete a first-year module, and the graduation rate for students entering in 2001 was about 14% (open entry mixes intent with persistence). A voluntary 20-question readiness quiz was taken by 7% of starters (199 of 2,686), and by 21% (606 of 2,919) after advisers contacted students; low scorers "felt confident" and seldom acted on advice. Taking the quiz predicted passing more strongly than its score did (selection, not an effect of the quiz).

[observation (researchers' and staff's counts of their own students); one participant's testimony; other: HarvardX and MITx registrants; other: open-enrolment MOOC learners; other: Open University part-time distance adults starting first-year mathematics; H13 and H19 sharpen (years-long study by adults mostly ends early); H22 sharpens (self-assessment unreliable; engagement is evidence); P2 sharpens (unchecked written proofs mislead judges); sources: ReichRV2019, Devlin2013, Schmoller2013b, Ekins2007, Calvert2016, InkelaarSimpson2015]

**For Archē.** None of these learners is the fixed audience, whose intent is given. But they are the nearest populations with data, and they say: an offer of years of free study loses most people early; a voluntary entrance check is skipped and its advice ignored; peers cannot judge proofs. Persistence is field I's question; what it means here is that the profile must not assume continuity (H22, H23), and the entrance examination should be part of starting, not an option (H22).

**Confidence.** Medium for these populations; low for the fixed audience.

### LS12. Programmes in which learners find theorems rely on a teacher who sets and tunes the lemma sequence, accepts any correct proof and judges it; they hide truth values, not only proofs

**Found.** Moore-method teachers supply a sequence of statements and tune it to the class: "A good class may get only half as many problems as a weak class, where lots of lemmas are needed." They accept "any correct proof of their own creation", do not distinguish lemmas from main theorems because students "build their own roads", and re-offer a technique through new problems ("second opportunities") when it is not discovered where planned. A written-proof grade of C means "I have doubts that they can give a correct proof of the theorem without help." Material counts as covered only when students "can apply it in new situations". Questions are phrased to leave the truth value open ("Is it true that…?"). The Ross Program sets PODASIPs, "prove or disprove and salvage if possible"; counsellors give feedback and assign revisions; "there is no numerical grading". The Moscow sheets are defended one to one and logged with a plus, no marks (scouting report). None of these programmes describes review. Their outcome studies are field B's (B16).

[expert testimony (practitioners and makers); other: US undergraduates after one-variable calculus (Moore); other: selected pre-college students (Ross, PROMYS); other: highly selected school pupils (Moscow, via the scouting report); H18 sharpens (finding theorems is scaffolded by teacher-chosen lemma sequences tuned per class); H22 sharpens (an ordinal "could do it without help" grade); H3 sharpens; P1 supports (working systems without grades); Q130; sources: Mahavier1999, Parker1992, MooreQuickStart2006, LegacyMethod, RossProblemSets, RossMath, scouting report]

**For Archē.** H18 has living precedents, and they show what the system would have to replace: a person who decides how many lemmas a learner needs, re-poses a missed technique, and judges the proof. "Prove or disprove and salvage" is a form that hides even whether a statement is true, which answers part of Q130. That these programmes keep nothing like review supports LS2's point that proof teaching has not solved retention.

**Confidence.** Medium that this is what practitioners do; low on what it achieves.

### LS13. No system was independently evaluated over years, on proofs, or with the fixed audience; the best-documented structure showed no gain over classroom teaching

**Found.** Across the forty systems met, independent controlled evaluations exist only for school and college problem solving (LS3, LS5), the longest about two school years. Proof systems have quasi-experiments within one course (LS6). Graph, explanation and technique projects have none (LS7, LS8). Retention systems have makers' logs (LS10). ALEKS, whose makers publish its structure and data in the most detail (field G, G6–G10), was "as good, but not better than" classroom teaching in two meta-analyses. Makers measure engagement (Duolingo's trials measured next-day return), their own tests (LS3) or pass rates (Math Academy's 95% first-try lesson pass rate, p. 300).

[our own inference across the sources of LS1–LS12; H16, H22 sharpen]

**For Archē.** The landscape supplies designs, not evidence that they work for Archē's learners. Every design choice it informs still needs a prototype with a measure the system did not set.

**Confidence.** Medium (absence claims are scoped to what was searched; section 8).

## 5. The case study's questions for field F

The case study routed 38 questions to field F (its section 5.14). "Answers" means the field settles the question as the ticket's test asks; "in part" means it gives precedents or evidence that narrow it; "does not bear" means nothing found applies. Blocking questions are in bold. Most answers are precedents (what working systems decided), not evidence of what works.

| Question | Verdict | What the field gives |
|---|---|---|
| Q04 when a small fact is its own unit | in part | Grain set by pass rates (Math Academy splits topics learners fail), by citation (ProofWiki, TheoremDep) or by editors; no evidence on which teaches best (LS9). |
| Q05 a layer beneath the library | in part | Proof tools teach logical moves as tool vocabulary and automate trivial facts by teacher-tuned rules whose boundary makers call "extremely vague"; Math Academy makes logic and sets ordinary topics in Methods of Proof (LS9). Option (c) has working precedents. |
| **Q18** which moves get technique units | in part | Only the Tricki (articles; stalled, each costing "a short survey paper") and Math Academy (technique × domain topics, practised as templates) made techniques units; checkers use one rule per connective plus named methods; Verbose Lean's "safe reversible" against "risky irreversible" split is a candidate rule; no evidence which moves deserve units (LS7, LS9). |
| Q26 must every proof serve as a first meeting | in part | The Lean game and Macbeth's course use designated introductions (a level that introduces each move; a build warning if none does); Arbital's "teaches" relation did the same; no outcome evidence (LS6). |
| Q31 showing a technique's relatives without an endless chain | in part | Arbital's hover summaries show a relative without leaving the page; the Tricki's parent–child hierarchy and "general discussion"; no evidence. |
| **Q37** what H15's clauses need | in part | Blueprints separate statement-uses from proof-uses, need cited lemmas only as statements, and track the recursive closure apart (LS4); Math Academy requires direct prerequisites passed, has a weaker "conceptual familiarity" edge with no review credit, and assumes the rest by transitivity; PSI thresholds ran 70–100% with no consistent dose effect (LS3); a formal pass overstated paper ability, 68% against 58% (LS6). Thresholds remain an owner ruling. |
| **Q38** what "locked" does | in part | Three working designs: forbid; lock tools but open every level, chosen by the learner; no lock with status recorded (LS4). Mastery locks raised own-test scores about 0.5 SD, near zero on standardized tests, 0.22 when controls had equal quizzing, and cost completion (LS3). No comparison of forbidding with withholding recommendation. |
| Q40 what is seen of units out of reach | in part | The Lean game shows locked items greyed with documentation open; Math Academy opens prerequisites in "reference mode"; Khan Academy removed its visible map, citing maintenance (LS4). No evidence. |
| **Q44** which proof first; one or several | in part (design only) | No system teaches several proofs of a theorem to a learner; ProofWiki lists proofs in order of addition; Arbital's primary lens aims at the likeliest reader; Metacademy "starred" a first resource (3 of 1,038); one randomised study favoured teaching forward chaining for geometry proof-writing (effect 0.93, 52 paid adults) (LS6, LS8). Nothing on how many proofs per lesson. |
| Q45 what route choice optimises | in part | Math Academy minimises explicit review and ranks tasks by "importance" (reviews knocked out plus content depending on the topic); unevaluated (LS1). |
| Q46 where hours come from before learners | in part | Math Academy's hours come from pooled logs, calibrated to "an average serious (but imperfect) student"; Metacademy fitted hours from reading length with no learner data and showed them (LS8). Measured costs elsewhere: Quantum Country 4 hours reading plus about 95 minutes review for 112 prompts (LS10). |
| Q48 which network function is importance | in part | Math Academy's "core topics" (topics often required, closed under ancestors); boundary abstracts warn that centrality in Mathlib tracks language infrastructure (field E). |
| Q49 what makes an honours-degree set; how techniques enter | in part | Math Academy builds courses as a superset of major textbooks and prunes school topics no university topic needs; LeanCamCombi maps Cambridge courses lecture by lecture; techniques enter only as named topics of a proofs course. |
| Q50 pinning a target to one formulation | in part | ProofWiki's family pages with one subpage per form; links go to the family unless a form is needed (LS8). |
| Q51 what to say when a learner goes against advice | in part | Math Academy avoids the case by offering only high-value tasks; Duolingo's visible decay meters drew practice aimed at the display (LS2). No evidence on wording. |
| Q53 thickening against extending; the band | in part | Math Academy holds the balance as a share of tasks (lessons available at least about 25% of the time; one lesson forced every about three reviews in a backlog). |
| Q54 is "the lesson on a theorem" a thing | does not bear | Arbital's vision of offering another explanation when one fails was never built at scale. |
| Q57 what is on a theorem's page unasked | in part | Arbital's rule: the primary view must link to, explain or summarise everything the other views hold (LS8). |
| Q60 how many explanations; what admits one | in part | Arbital's admission rules; ProofWiki admits any valid proof; Math Academy keeps one explanation per lesson refined by data; the binding constraint was supply (LS7, LS8). |
| **Q78** are chosen probes ordinary work; can protection be implicit | in part | Working systems call system-chosen reviews and quizzes ordinary work; Duolingo folded review into one path; every system with retention data schedules review explicitly; implicit protection is untested and its main precedent's maker says it often fails for proofs (LS2). |
| Q79 grain of a profile entry | in part | Per topic repetition state (Math Academy), four ordered levels per skill (Khan Academy), a probability per topic (Alcumus), three values per requisite (Arbital), goal-level edges (Metacademy), eight statuses (blueprints); none per facet (LS4). |
| Q85 size of the entrance examination | in part | Math Academy 20–60 adaptive questions, about ten topics informed per question; its Methods of Proof diagnostic took one adult 34 questions and about an hour; a full gap diagnostic 80 questions and about three hours; ALEKS about 29 (G9); a voluntary quiz was taken by 7–21% and its advice ignored (LS11). |
| Q104 is H11's fallback acceptable | in part | Teaching systems wrap or replace the reference library; formal course libraries replace lecture proofs by derivations from general theorems (LS6). Supports P8; sharpens H11. |
| Q106 what sets build order | in part | One blueprint toward one target with a committed team finished in about three weeks; a volunteer-facing skeleton of dead links did not get filled (LS7). |
| Q109 enough learners per unit | in part | Every fitted mechanism pools data; Duolingo's content features over-fitted and could not start new courses; per-user scheduling needs about 35,000 reviews per user, and a learner's own moving average nearly matches it (LS10). |
| Q110 what a cluster is | in part | No system stored clusters with boundaries; the Tricki navigated by subject and by kind of problem; Metacademy computed a target's ancestor set. |
| Q112 target-down study | in part | Math Academy goes bottom-up but defers missing foundations until a course needs them; blueprint work proceeds above unproved lemmas and is recorded as local (LS4). |
| Q114 near neighbours at first meeting or later | in part | Math Academy spaces related topics apart ("non-interference", citing arithmetic-fact and word-list interference); Moore teachers pose near neighbours and counterexamples at first meeting. The two practices conflict and neither is tested on proofs; field A's prompted-comparison finding (A12) bears. |
| Q121 what must exist before a theorem is offered | in part | Math Academy requires a lesson to cover all problem types and reach a high pass rate; reference projects publish incomplete units with visible states (stubs, "wanted proofs", grades) rather than gate (LS8). |
| Q130 what to hide for a learner who will find a theorem | in part | Moore teachers phrase statements as open questions and forbade textbooks; Ross sets "prove or disprove and salvage"; the Lean game shows locked items, so it does not hide (LS12, LS4). |
| Q138 kinds of sitting | in part | Math Academy offers a menu of lessons, reviews and quizzes against a daily target; spaced-repetition users keep a separate daily review of 15–20 minutes; Duolingo merged both into one path; self-pacing without deadlines lost learners (LS3). |
| Q139 how much new per lesson | in part | Math Academy: one topic of 3–4 small steps, split when it overloads; no proof data. |
| Q148 what of the learner's writing is kept | in part | Proof tools keep the typed proof (the Lean game per level); Deep Thought pools logs to build hints for later learners; Moore and Ross teachers grade and ask for revisions; no system re-shows a learner's earlier proof at review; a practitioner holds that writing the items is the understanding (LS10). |
| Q149 a held prerequisite found not held | in part | Math Academy retries, then reviews the "key prerequisite", then reopens prerequisite lessons, unstudied by the maker's account; ALEKS removes the item (G). |
| Q153 referring to what the library does not hold | answers (as practice) | Every system used an identified placeholder: red links, dead links with stub labels on the target, "wanted proofs", "not ready", a list of concepts to add; the Lean game warns the author at build time (LS8). No learner evidence is needed for this design choice. |
| Q154 lesson computed once or piece by piece | in part | Math Academy recomputes reach after each task but keeps the menu stable. |
| Q156 what is seen of what is in reach | in part | Math Academy shows a small menu, percent complete and a completion date; one learner had "no sense of… where they're coming from in the map of the course"; Khan Academy removed its map. |
| Q157 where a proved property of an example lives | in part | ProofWiki makes it a theorem page with a category of results about the example (option c). |

## 6. What the evidence says about each hypothesis

Only hypotheses the field bears on are listed. "Against" means the evidence goes against the hypothesis as stated.

| Hypothesis | Verdict | Findings |
|---|---|---|
| H3 techniques understood like theorems; every proof shows where else its techniques appear | Sharpens: the one technique catalogue stopped for lack of writers; no system recognises a technique in a learner's proof; Math Academy names the technique so the learner never chooses it | LS1, LS6, LS7, LS9 |
| H4 small units in clusters | Sharpens: grain everywhere set by pass rates, citation or editors; no system stores clusters | LS9 |
| H5 many proofs and explanations, each with prerequisites | Supports as design (ProofWiki, Arbital, Metacademy), untested with learners; sharpens: explanations were the scarce input | LS7, LS8 |
| H6 idea and packaging | Supports weakly (proofs grouped by approach) | LS8 |
| H8 the library keeps finding proofs | Sharpens: open addition of proofs works for references; explanation supply failed with volunteers | LS7 |
| H10 content in git, validated, reviewed | Weak support: live proof tools keep exercises as source files built and checked; the closed, unverified tool stopped (one case) | LS6 |
| H11 source universe and fallback | Sharpens: teaching systems wrap the reference library; course formalisations replace lecture proofs by general ones | LS6, Q104 |
| H12 start where proofs begin | Sharpens: the largest adaptive system stops at an introductory proofs course | LS1 |
| H13 no courses; a subject lived with for years | Sharpens: adults studying alone or part-time mostly stop; self-pacing cost completion | LS3, LS11 |
| H14 any unit at any time | Sharpens: three lock designs in use; large systems narrowed choice; no outcome evidence | LS4 |
| H15 unlocking rule | Sharpens: blueprints give a working reading of both clauses; mastery locks help mostly on own tests; a formal pass overstates | LS3, LS4, LS6 |
| H16 paths built on Math Academy's principles | **Against as stated**: the principles carry no evidence about proofs or this audience, and the signature mechanisms are unevaluated by the maker's account; sharpens: use them as designs to test | LS1, LS2, LS5, LS13 |
| H18 find theorems for oneself | Sharpens: precedents rely on a teacher who tunes lemma sequences and judges; "prove or disprove" hides truth values | LS12 |
| H19 hours spent in Archē; learner chooses | Sharpens: self-pacing cost completion; large systems narrowed choice | LS3, LS4, LS11 |
| H20 check, recognise techniques, show approaches, notice reliance | Sharpens for checking (narrow domains; a pass is not understanding); **against** as a near-term expectation for the rest (no precedent) | LS6 |
| H22 a faithful profile | Sharpens: own tests overstate; self-placement ignored; a learner's own recent record predicts recall | LS3, LS10, LS11 |
| H23 prevent un-learning first | Sharpens: explicit review supported for prompts; implicit protection untested and warned against for proofs | LS2, LS10 |
| P1 no points or leaderboards | Supports weakly: problem-sequence programmes run without grades; a visible decay display distorted practice | LS2, LS12 |
| P2 profile from ordinary work | Sharpens: working systems call chosen reviews ordinary work; no data on how learners treat them | LS2 |
| P3 AI spent when a unit is made | Supports by inference (authoring supply was the binding constraint); hints can be computed in advance from pooled logs; sharpens: practitioners say writing one's own items is the understanding | LS6, LS7, LS10 |
| P4 three content states | Sharpens: every reference project used more than three states | LS4, LS8 |
| P5 one thing of one kind, attachments, computed lesson | Supports as design (Arbital lenses); sharpens (Math Academy fuses technique and domain) | LS8, LS9 |
| P6 reasons on connections | Supports as feasible: 81% of Metacademy's 985 edges carry one | LS8 |
| P7 hours out of the daily view | Against in practice (two systems show hours), untested | LS4, LS8 |
| P8 alternative proofs in Archē's own Lean project | Supports: teaching systems build their own library layer | LS6 |
| P9 gaps on routes set build order | Sharpens: worked with one target and assigned authors; failed with a volunteer-facing skeleton | LS7 |

## 7. Systems the second wave should take apart

In order of priority. Each needs a learner account or the source code, and a list of the questions it should settle.

1. **Math Academy.** H16 names it, and it is the only working system that combines a large prerequisite graph, weighted "encompassing" edges, implicit review and hard gating, and has begun proof courses. A teardown should work through Methods of Proof (and Real Analysis if released) with a learner account, record how proof items are answered and checked, and test whether review protects proof topics (LS1, LS2; Q37, Q38, Q78, Q85, Q149).
2. **The Moscow problem sheets (listki), School 57.** Routed to field F's teardown by the scouting report. The nearest working system to H18 with a judge: sheets solved alone, written up and defended one to one, the next required sheet locked until the last is closed (LS12; Q38, Q130, H18, H22). Needs Russian sources.
3. **Lean blueprints, read as a learner profile.** Map the status lattice (can state, can prove, locally complete, fully proved, not ready) onto H15 and the profile, and test it on the case study's cut (LS4; Q37, Q38, Q112, P4).
4. **The Lean game server and the Natural Number Game.** Open and live; computes prerequisites from proofs, lets the learner choose lock strength, introduces each move in a designated level, and keeps anonymous play statistics that could show whether "relaxed" is used (LS4, LS6; Q26, Q38, Q40, Q153).
5. **Arbital (through its LessWrong import) and the Tricki's 305 articles, as corpora.** Count lenses per page and recover the requisite structure actually written; classify the Tricki's techniques against the case study's moves to get evidence on technique grain (LS7, LS8, LS9; Q18, Q44, Q60, H3, H5).
6. **Quantum Country and Orbit.** The only system found with expert-written review prompts for conceptual technical material read by self-directed adults, with experiments in production. Ask for citable data and test whether prompts can be written for proofs (LS10; Q78, H23, P3).
7. **The Open University's upper-level pure mathematics (M208 and after).** Adults studying proof part-time over years, with tutors marking written proofs every few weeks; the nearest institutional analogue to the fixed audience. Its reports were blocked here (LS11; H13, H22, Q148).
8. **Keller's PSI at its height, and Waterproof or Verbose Lean.** PSI is the closest historical case of self-paced study with locks for adults, with a known failure mode; Waterproof and Verbose Lean are the most configurable teaching checkers, with the most evaluation (LS3, LS6).

Not recommended: Knewton (little public about its mechanics), Squirrel AI (claims revised, maker-only evidence), Alcumus (simple and well described in one post), ALEKS beyond what field G holds.

## 8. What was left out, and follow-ups

**Left out by boundary.** AI tutors and AI grading (field H), rewards, streaks and persistence (field I), teaching traditions (field C), reference libraries as libraries (field E), and outcome studies of inquiry-based courses (field B, B16). Each is cited where it touches a finding.

**Left out for size.** Kumon and other worksheet systems for children; Project Euler and other problem sites for adults (its rule of revealing a problem's solution forum only after a solve bears on Q130); chess and language systems beyond Duolingo (field J for chess); Squirrel AI and other Chinese systems beyond one article; Mathigon, Desmos and visual systems; Wikipedia's mathematics project; non-English proof tools other than the French ones. [To be revised when the completeness critic's follow-ups return.]

**Sources that matter and could not be read** (for the owner to fetch). VanLehn 2011 full paper; Kulik, Kulik and Cohen 1979 (PSI completion); Kulik and Fletcher 2016; Pane and others 2014; Steenbergen-Hu and Cooper 2014; the Khan Academy NBER trial; Sherman 1992 and Buskist and others 1991 on why PSI faded; Wemmenhove and others 2026 on proof structure after Waterproof; Mostafavi and Barnes on Deep Thought's mastery gating; Carter and Monks on Lurch; the 1985 Geometry Tutor and ANGLE evaluations; Arbital's unpublished design document; the Open University's own retention reports; Reich 2014 on completion by intent. One source was readable but is marked private by its author and asks not to be cited: a 2022 letter holding the only multi-year, partly randomised retention data found for conceptual prompts in self-directed adults. Nothing from it is used; the owner may wish to ask the author for a citable version.

**Follow-up questions proposed.**

1. *For a teardown of Math Academy (second wave):* how are proof items answered and checked now, and does review protect proof topics? (LS1, LS2)
2. *For field G:* can the blueprint status lattice (LS4) serve as the profile's grain for H15, with facets (Q79)?
3. *For field I:* PSI's completion cost and the adult dropout figures (LS3, LS11): what kept the few who persisted?
4. *For field H and field K:* if machine authoring removes the supply constraint that stopped Arbital and the Tricki (LS7), what quality check replaces the volunteer editor?
5. *For field A:* Math Academy's non-interference principle (space related topics apart) against field A's prompted comparison (A12): which holds for near-neighbour theorems (Q114)?

## 9. Objections and answers

*To be written after the attack.*

## 10. Sources and how they were read

*To be compiled from the strand notes.*

## 11. How the report was made

*To be completed.* The sweep ran as one workflow (wf_25ea54d9-d5f) with four agents in parallel, one per strand (S1 adaptive and mastery systems; S2 proof checkers; S3 graph, explanation and technique projects; S4 retention, adults alone, problem sequences). They used 48 web searches, none refused, and read about 43 sources in full. Blocked downloads are listed in section 10.
