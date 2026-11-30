<!-- STATE
Milestone: first draft, folded from the sweep (30 November 2026). The attack has not run yet; sections 8 (objections) and parts of 10 are placeholders.
Done: plan; sweep of nine strands S1-S9 (workflow run wf_8b23522d-236, 9 agents, all returned); draft of sections 1-7, 9 and 10.
Next: attack by separate agents (findings in groups, the question table, the summary, source labels); answer every objection in section 8; correct the body; check corrections appear; trim the summary to one page; final commit "Field A report: complete".
Scratch notes and downloads live outside the repository and do not survive the container. A fresh session resuming from here should run the attack on this draft, using the source labels in section 9 as given.
-->

# Field A report

The science of learning and memory, surveyed for Archē. Ticket #14, first research wave, round one. Written on 30 November 2026 by an unattended session.

**How to read it.** Section 1 is for the owner. Section 3 gives the findings, each with its grade. Sections 4 and 5 answer the ticket's own questions and the case study's 47 questions for field A. Section 6 lists the verdict on each hypothesis. Section 7 says what was left out. Section 8 records the attack and the answers. Section 9 lists every source and how it was read. Section 10 says how the report was made and what it cost.

## 1. Summary for the owner

*Placeholder until the attack has run; see section 3 for the findings as drafted.*

## 2. Labels and grading

- **H1–H27** are the hypotheses of the vision statement. **P1–P9** are its nine unruled proposals, numbered as in the case study (section 1.2 there): P1 no points or leaderboards; P2 the profile is drawn from ordinary work after the entrance examination; P3 AI is spent when a unit is made; P4 three content states; P5 a unit is one thing of one kind, with explanations, examples and exercises attached and the lesson computed; P6 every connection carries a checkable reason; P7 estimated hours stay out of the daily view; P8 alternative formal proofs in Archē's own Lean project; P9 gaps on routes set the build order.
- **A1–A18** are this report's findings. **Q04, Q07, …** are the case study's questions (its section 5).
- **Kind of evidence:** controlled study (an experiment with a comparison group; "meta-analysis" when many are pooled), observation (no manipulation), expert testimony (a narrative review, a framework, an interview), our own inference.
- **Who was studied:** school pupils, undergraduates, mathematicians, or "other:" with the exact population. The fixed audience, adults who study proof-based mathematics for years for its own sake, was studied by no source found. So every step from a source to Archē is our own inference, even where it is not marked.
- **Material:** almost nothing used proofs. Each finding says which sources did.
- **How a source was read** (section 9): read in full; read in part (which parts); abstract only; search snippet only; summary only (fetch tool); known only from another source's account; not read. "Read" means a reading agent downloaded the file and read the extracted text. Labels were never raised after the fact.
- **Effect sizes.** *d* or *g* is the difference between two groups in standard deviations of the test score: about 0.2 is small, 0.5 medium, 0.8 large. *k* is the number of studies or comparisons pooled. *r* is a correlation, from −1 to 1. A 95% confidence interval (CI) is given in brackets where the source gave one.

## 3. Findings

All eighteen findings rest on learners and material other than Archē's. Each says what was found, its grade, the hypotheses it bears on and in which direction, what it means for Archē, and the confidence held.

### A1. Spacing helps in mathematics, but less and less reliably than in word learning; a fixed ladder of widening gaps is not supported

**Found.** Spreading retrieval of one objective across weeks raised end-of-term scores in an undergraduate calculus course (N = 180; 0.77 against 0.71, Hedges' *g* = 0.32), while scores during practice were lower for the spaced items. The same design in eight other STEM courses (N = 578) gave a mean gain of 1.50 percentage points (95% CI −0.18 to 3.26); only 2 of 9 courses showed a reliable effect. In both, the spaced items were also practised more recently before the fixed test, which flatters spacing. Of two controlled studies that held the delay equal, one found no effect of spacing on a counting procedure (N = 235) and one found a large effect at four weeks but none at one week (64% against 32%). Nine practice problems in one sitting did no better than three at one or four weeks. Across verbal studies, the best gap grows with how long the knowledge must last, and is "well in excess of 1 day" for long retention; gaps that widen by a fixed rule did no better than equal gaps (*g* = 0.03 over 54 effects). For vocabulary relearned over nine years, 13 sessions 56 days apart matched 26 sessions 14 days apart.

[controlled studies and meta-analyses; undergraduates (calculus, STEM courses, a counting procedure), mostly young adults on verbal material, other: four psychologists over nine years; no proofs; H23 supports in direction; H17 sharpens (thicken across sessions, not by massed repetition); P2 sharpens (scores during practice mislead); sources: Lyle2022, Bego2024, Ebersbach2020, RohrerTaylor2006, Cepeda2006, Latimier2021, Bahrick1993]

**For Archē.** Spacing is a sound default, not a law. Expect small and uneven gains with mathematics, and measure them in a prototype. Set gaps of days to weeks that lengthen with the time a unit must be kept, not a fixed widening ladder. Do not read accuracy on a massed run of items as what is held.

**Confidence.** Medium that spacing helps mathematics at all; low on its size. Medium-high for verbal material.

### A2. Recalling helps memory for facts and prose; for problem solving and complex material the evidence is weak and disputed, and much of the gain is repeating the same answer

**Found.** Practising retrieval beats restudy for words and prose (*g* = 0.50 over 159 effects, almost all undergraduates; 0.73 with feedback, 0.39 without). Without feedback, practice on which learners succeeded half the time or less gave no advantage (*g* = 0.03). For worked examples of problem solving, four experiments found a small, non-significant difference (*d* = 0.19, CI crossing zero); the authors call the effect "small at best" for material with many interacting parts, and a reanalysis finds a small positive effect four times as likely as none. Free recall of science texts beat drawing concept maps at one week (*d* = 1.50). An expert review says retrieval benefits "have yet to be demonstrated for mathematics tasks other than fact learning". Across 192 effects, testing transfers to new questions modestly (*d* = 0.40); the effect is 0.28 when the practice and final answers differ, and corrected for publication bias it is "effectively zero" when neither the same answer nor elaborated retrieval is present. Practising related material helped untested material by *d* = 0.16 (CI −0.10 to 0.43). Classroom experiments with rephrased questions showed smaller effects than those with repeated ones. The one university mathematics study found (a number theory course, 72 students) compared two kinds of test, not test against no test, and its statistics do not cohere.

[controlled studies and meta-analyses, plus expert testimony; undergraduates (prose, circuits, probability, science texts, number theory), other: medical students; no proofs; H23 and H22 sharpen; H20 silent; P2 sharpens; sources: Rowland2014, VanGog2015, KarpickeAue2015, KarpickeBlunt2011, PanRickard2018, Agarwal2021, RohrerEtAl2020, Szabo2023]

**For Archē.** Do not assume that recalling a proof or technique strengthens it as recalling a fact does. The form with most support is integrative retrieval after a delay, with feedback: rebuild, explain, or solve a new instance. Immediate re-solving after a worked example has least. A repeated success on the same item is weak evidence that a unit is held; fresh variants are the method the mathematics studies use.

**Confidence.** High for facts and prose. Low on the direction for proofs.

### A3. Every probe also teaches, and its format, cueing and timing change what it measures

**Found.** Foundation-year students answered algebra items more accurately as multiple choice than as constructed answers (75.7% against 64.7%), most on inverse items, where they could check options instead of doing the work. Recognition final tests show smaller testing effects than recall (*g* = 0.31 against 0.57). People who never studied Spanish recognised 62% of Spanish words on a test where they recalled 1%. The testing literature rejects the assumption that measuring memory leaves it unchanged. Performance during learning is "often an unreliable index" of learning, and some manipulations affect performance and learning in opposite directions (expert review, abstract only).

[controlled studies, observation, expert testimony; other: UK foundation-year students in algebra, undergraduates, other: US adults; no proofs; P2 sharpens and partly goes against; H22 sharpens; sources: SangwinJones2017, Rowland2014, BahrickPhelps1987, KarpickeBlunt2011, SoderstromBjork2015]

**For Archē.** A diagnostic probe and an ordinary exercise cannot be kept apart by their effect on the learner: both teach. Each attempt should be stored with its format, its cues and how soon it followed related work, and cued, recognition or massed attempts should count less. If "ordinary work" (P2) means work during acquisition, the profile reads the signal this literature calls least reliable; it needs delayed, varied items in ordinary work. *Against P2 as worded:* the proposal is workable only if ordinary work includes such items.

**Confidence.** Medium-high on the direction; the weights are unknown.

### A4. Over years of disuse, much is lost in the first three to six years and the rest fades slowly; what survives depends on the test, on spaced re-use, and on the kind of knowledge

**Found.** The ticket asked four things.

- *How much survives.* School Spanish declined steeply for the first 3 to 6 years, then held for decades (one study, abstract only). Former students of a cognitive psychology course (N = 373, 3 to 125 months) declined for about 36 months, then held above chance; recognition never fell below 63%. Medical knowledge declined without a plateau: from about 40% correct in medical school to 15–20% after 25 years (abstract only). Reviews: two-thirds to three-quarters kept after a year (abstract only), and school curves decline less than laboratory curves.
- *Depth of original learning.* Learners who learned more keep more, but there is no sign that they forget more slowly; within one course the grade explained 5.6% of retention variance. "Level of original training" in the Spanish study was the number of courses, which mixes amount with spacing.
- *Whether revisiting keeps it.* Spaced relearning kept vocabulary for years: recall after eight years was 15% after 30-day gaps against 6% with no gap, and 13 sessions 56 days apart matched 26 sessions 14 days apart. In the lifetime study of school mathematics, by the accounts of its author and of a reviewer (the paper itself could not be opened), people who took courses beyond calculus showed no loss of algebra after 50 years. Physics majors kept mechanics; non-majors lost 60% on the written analytic part (abstract only).
- *Whether adults know what they still know.* At long delays, former students' confidence was at the guessing level while their performance stayed above chance; confidence explained 7.2% of performance on average. Alumni inflated their recalled grades (81% of errors went upward).

Two further results. Names faded faster than concepts (floors at 27 and 39 months), and the one test of relations between concepts also declined early, then held above chance. Knowledge that can no longer be recalled or recognised often shows as faster relearning, even after about 30 years (returnees' vocabulary; abstract only and small case studies).

[observation (all cross-sectional; volunteers) and quasi-experiments; other: US adults who studied school Spanish; other: mature part-time Open University students (UK); other: Dutch medical students and doctors; other: former undergraduates and four psychologists (vocabulary); other: about 1,700 US adults (school algebra); undergraduates (MIT); no proofs; H23 supports for vocabulary and school mathematics, silent on proofs; H17 supports thickening through re-use; H22 and P2 sharpen; P6 and H17 partly against the assumption that connections are the durable part; sources: Bahrick1984, Conway1991, CustersTenCate2011, Custers2010, SembEllis1994, Semb1993, BahrickPhelps1987, Bahrick1993, BahrickHall1991 via EdWeek1991 and Willingham2015, Pawl2012, BahrickHallDaCosta2008, Ebbinghaus1885, MacLeod1988, Hansen2002, DeBotStoessel2000, Geary2024]

**For Archē.** The age of evidence matters most in the first few years; a curve borrowed from experiments lasting weeks would overstate later loss. A theorem's name, statement, relations and proof should not share one decay rule. Later work that uses earlier units plausibly serves as review, at least for school mathematics, but whether using a theorem keeps its proof is untested. For a returning adult, self-report of present knowledge probably understates it and reported history overstates it; the most sensitive probe is how fast they relearn, so time and hints taken to rebuild should be stored.

**Confidence.** Medium on the early steep phase (three domains agree); low on the plateau and every number; none for proofs. The ticket's required full reading of Bahrick and Hall (1991) could not be done (no open copy): flagged.

### A5. Learners judge their own understanding poorly; a judgement becomes accurate only after a delayed, unaided attempt, and then the attempt is the evidence

**Found.** Across 115 studies, people ranked their understanding of texts they had just read barely above chance (a correlation of 0.18, about 54.5% accuracy in ranking pairs); writing a summary after a delay, or a practice test, improved it. In flashcard study, learners dropped items after one correct recall (58% of drops) and did worse than when they could not drop items (63% against 59%, not significant once early quitters were excluded). Most undergraduates who did better with spacing reported massing as more effective (90% against 72%, through a review). Pupils gave credit to 73% of their own wrong definitions without a standard and 44% with one; college students stayed overconfident even with standards; feedback on the accuracy of self-assessment did not improve later self-assessment in two experiments with pupils. Self-assessments correlate loosely with others' judgements (*r* about 0.2 to 0.8), and when they counted toward a grade the link vanished. Trying to explain lowers felt understanding, but also when people explain something else, or copy text. Judgements made after a delayed attempt to recall from a cue alone were very accurate (gamma above 0.9, through a review).

[controlled studies and meta-analyses, observation, expert testimony; mixed ages from school pupils to older adults; undergraduates; other: online adults; texts, word pairs, definitions, devices; no proofs; H15 goes against a felt "fully intelligible" as the test; H22 and P2 sharpen; H19 goes against leaving review to the learner; sources: YangEtAl2023, Prinz2020, KornellBjork2007, Bjork2013, Lipko2009, RawsonDunlosky2007, Dunlosky2011, Raaijmakers2019, Nederhand2018, Andrade2019, Dunning2004, RozenblitKeil2002, Meyers2023, Conway1991]

**For Archē.** A learner's "I understand this" or "I know this" should neither move the profile nor remove a unit from protection against un-learning. "Statement fully intelligible" (H15) should rest on something produced after a delay, not on a feeling. A self-compared typed proof will over-credit wrong steps; a step-by-step standard may reduce this (untested for proofs). Self-assessment is worth keeping as practice and as a measure of calibration, not as evidence that writes the profile; if it could unlock units it would carry stakes and inflate.

**Confidence.** High for texts and word material; medium for definitions; the step to proofs is our inference.

### A6. Giving learners control over their study has no average effect on knowledge; control over sequence is the safest kind; the claim that it helps the knowledgeable is thin

**Found.** Three meta-analyses, read as abstracts only: learner control in educational technology had an effect "almost zero" (*g* = 0.05, 29 effects, mostly school pupils; mathematics *g* = −0.03 by a third-party summary); in adult training more learner control was "no different" overall but helped cognitive skills and very near transfer more than recall; in adult web-based instruction "sequence control is the only type that generally does not harm either learning or reactions". The handbook chapter says control helps with high prior knowledge and added support, and that "there is little empirical evidence supporting these claims". Choosing which items to study helped undergraduates who used a good strategy, fewer than half of them; a selector using the learner's own history matched learner choice, one aimed at nearly-learned items beat it, and one using group norms did worse. In one small study of vocational trainees, a shortlist chosen by the system with the learner choosing inside it raised learning with effort, not interest. Reading-order studies (A15) point the same way: newcomers to a topic understood more from a coherent order, readers with some knowledge did as well choosing their own.

[controlled studies and meta-analyses (abstracts), expert testimony; school pupils, other: adult trainees, undergraduates, other: Dutch vocational trainees in health sciences; no proofs; H14 weak support for free order; H19 sharpens; H16 supports a computed default; sources: Karich2014, TUMKarich, Carolan2014, LandersReddock2017, ScheiterLC2021, TullisBenjamin2011, MetcalfeKornell2005, Atkinson1972, Corbalan2008, Salmeron2005, Salmeron2006]

**For Archē.** Free choice of order is unlikely to cost understanding, and it is unlikely to add any by itself. What the evidence supports is a computed default order or shortlist with free override, which matters most for newcomers to an area. Whether free choice should widen as the profile shows knowledge (the ticket's question on H14) is weakly supported in direction, with no threshold.

**Confidence.** Medium that control adds nothing on average to knowledge; low on every moderator, because none of the four required full texts could be opened (flagged).

### A7. Help that aids a newcomer hinders a knowledgeable learner (expertise reversal)

**Found.** Across 60 experiments, instructional assistance raised learning for learners with low prior knowledge (*d* = 0.51, CI 0.26 to 0.75) and lowered it for those with high prior knowledge (*d* = −0.43, CI −0.65 to −0.21), with very high spread. Reviews of controlled studies report the same reversal for worked examples against problem solving, for explanations of the reasons for each step, and for fading. Material with many interacting parts was learned better when its elements were first shown separately, but only by newcomers: in four small experiments with trade students and apprentices (11 to 21 per group), the advantage appeared for those new to the topic and vanished for those who knew more; with accounting undergraduates it reversed with expertise (abstract only). "Expertise" in these studies is prior knowledge of the specific material, often a median split on a short test, not general mathematical maturity.

[controlled studies (meta-analysis), expert testimony over controlled studies; school pupils to adults in higher and vocational education, other: trade students and apprentices, undergraduates (accounting, engineering); no proofs; H4, H16 and P5 sharpen: attached help must be withdrawn as the record grows; H15 sharpens: what is "within reach" depends on the learner's schemas; sources: Tetzlaff2025, Kalyuga2007, Chen2017, PollockThesis2000, Blayney2010]

**For Archē.** Give support by default for unfamiliar material and remove it as the profile shows knowledge. The cost of redundant help to a knowledgeable learner is real, and Archē's audience will often be knowledgeable in the neighbourhood of what they study. This argues for a lesson computed per learner (P5), and against one fixed lesson per theorem.

**Confidence.** Medium on the direction; low on transfer to experienced adults and to proofs.

### A8. How a proof is read can be trained cheaply; line-by-line commentary written for a proof did not help and was retained worse

**Found.** About 20 minutes of generic training in explaining each line to oneself improved comprehension of short proofs, against untrained readers who were also asked to comment on each line: *d* = 0.95 with 76 mathematics undergraduates; in a first-year calculus lecture *d* = 0.41 at once and 0.35 twenty days later on a different proof (107 students). The proofs were 8 to 10 lines of elementary number theory, and comprehension was tested with the proof in view. No independent repeat was found. Proofs presented with spoken, highlighted line-by-line commentary ("e-Proofs") matched plain text at once and lost more over two weeks (2.8 against 1.3 points out of 18; 49 students, one proof), and readers made less effort when the audio was off. Across 64 reports, prompting people to explain to themselves helped (*g* = 0.55), less so against a group given the explanations written out (*g* = 0.35); specific and general prompts, and their timing, did not differ detectably. In mathematics, self-explanation gives small to moderate immediate gains with little evidence on retention, and one meta-analysis found that adding self-explanation prompts to worked examples made them less effective (abstracts only). The "reading a proof may be passive" claim the case study leaned on comes from a framework that classifies by visible behaviour, whose authors concede deep covert processing and whose ranking has not been tested systematically.

[controlled studies and meta-analyses; undergraduates in mathematics (short proofs: the only proof studies in this finding); mixed, mostly undergraduates (text, problems); school pupils to postsecondary (procedures); H20 silent; H5 and P5 sharpen: explanations attached per proof are not shown to help, generic support is; P3 supports: the training is written once; sources: Hodds2014, Roy2017, Bisra2020, RittleJohnson2017, Barbieri2023, ChiWylie2014, Thurn2023]

**For Archē.** A default for the first reading of a proof has support: generic self-explanation training, then reading with the text in view. Full commentary written for each proof cost authoring and retention in the one test. "Commentary on request, or after an attempt" fits the evidence, but no study tested that order. No study measured whether a learner could later produce the proof, so nothing licenses moving a profile from "read" to "produced" without a production task.

**Confidence.** Medium for short proofs and comprehension; low for long proofs and for producing proofs.

### A9. Worked examples and fading are supported for procedures; the one design for proofs is a worked example of finding the proof

**Found.** For novices on procedures, an example before a problem beat a problem before an example (103 secondary pupils, circuits). Fading worked-out steps, last steps first, helped near transfer (abstract only); combined with prompts to name the principle behind each step it helped far transfer (abstract only). The pace of fading should follow prior knowledge: in one study engineering undergraduates new to the material did better without fading, and those who knew more did better with it (through a review). Worked examples in mathematics give a medium effect on average (*g* = 0.48, abstract only). The only worked-example design for proofs found, for grade-8 geometry, works the finding of the proof: a provisional claim, empirical exploration, a deliberately redundant list of candidate arguments, the learner's own sketch, the proof as cloze text, and a look back at the method. A classroom comparison reportedly favoured it (search snippet only; paywalled).

[controlled studies, meta-analyses (abstracts), expert testimony; school pupils (circuits; geometry proofs, aged about 13–14), undergraduates (engineering); H16, P5 sharpen; H18 bears (the design contains an attempt); sources: vanGog2011, Renkl2002, Atkinson2003, Kalyuga2007, Barbieri2023, Gross2003, Reiss2008]

**For Archē.** A worked example of a proof that computes nothing can still exist: the trace of choosing its arguments. Faded stages can end in a quick probe and so produce evidence like exercises. No rule for what to fade in a proof, or in what order, has been tested.

**Confidence.** Medium for procedures; low for proofs.

### A10. Attempting a problem before being taught helps conceptual understanding a little, but only when the teaching that follows works on the attempt; unaided discovery loses to teaching

**Found.** This tests H18 against the productive-failure literature by name. Productive failure is a design in which learners first attempt problems they cannot yet solve, then are taught. Across 53 studies (166 comparisons), problem solving before instruction beat instruction first on conceptual knowledge and transfer (*g* = 0.36, CI 0.20 to 0.51), with no cost to procedures (*g* = −0.03); in randomised comparisons alone the effect was 0.25 (CI 0.04 to 0.47). It favoured instruction first for pupils in grades 2 to 5. The gain was larger when teaching built on the learners' solutions (0.56 against 0.20), a contrast between studies, confounded with design. Several intervals printed in the paper's subgroup tables do not contain their own estimates, so the undergraduate subgroup is not used. A review says problem solving first helps "only if" contrasting cases or teaching built on students' solutions follow; invention without the later showing was only level with being told. Across 108 studies, discovery with no instruction lost to explicit teaching (*d* = −0.38; adults −0.26, mathematics −0.16), while guided discovery won (*d* = 0.30; adults 0.44); generating an answer instead of being taught did not help (−0.15). A failed attempt to recall a fact before being shown it improves memory of it, but questions requiring complex inference beforehand "tend not to benefit learning", and 78% of surveyed people wrongly rated reading as more effective. People who solved problems themselves recalled the solutions after a week far better than people shown them, but only when the link between problem and solution was meaningful (abstract only).

[controlled studies and meta-analyses, expert testimony; school pupils in grades 6 to 10 and undergraduates (school mathematics and science concepts); children to adults; no proofs; H18 supports "find before being shown" with conditions, goes against any version in which the learner is never shown, and is silent on which theorems the system should recommend; H22 sharpens (learners misjudge what helps them); P3 sharpens; sources: SinhaKapur2021, Loibl2017, SchwartzMartin2004, SchwartzBransford1998, AlfieriDiscovery2011, Mayer2004, Kirschner2006, PanCarpenter2023, KornellHaysBjork2009, Richland2009, DominowskiBuyer2000]

**For Archē.** An attempt before being shown is supported, by about a third of a standard deviation, for conceptual outcomes, with school concepts usually taught by a teacher. Every attempt should end in a showing, and the showing should meet the likely attempts: contrasting cases, the tempting wrong routes. Whether a showing written in advance can do what a teacher building on a pupil's attempt does is untested (P3). A short "predict the statement" step before reading is supported for recall only. Nothing says which theorems suit an attempt, how long to persist, or what an unsuccessful attempt should write to the profile; our inference is that it should not count against the learner.

**Confidence.** Medium on the direction; low for adults working alone on proofs.

### A11. Feedback works through what it says; praise and comparison weaken it; help on demand is misused; corrected errors return

**Found.** Feedback raises performance on average (*d* = 0.48 over many studies; 0.42 in controlled studies), yet 17% of effects were negative, and in an older meta-analysis over a third of feedback interventions lowered performance (abstract only); the closer it moves to the self, the weaker. Feedback with high information (0.99, *k* = 42) beat corrective feedback (0.46) and reward or punishment (0.24). A review advises against normative comparisons, praise, and hint ladders that always end in the answer. Whether feedback should be immediate or delayed is contested: delay helped on new exam problems in an engineering course while students said immediate feedback helped them most (abstracts only). Learners use help poorly: they jump to the final hint or never ask. Even so, in a logic-proof tutor hints raised the number of proofs attempted and completed, persistence and grades (abstract only), and in a geometry-proof tutor feedback giving goal information beat yes/no feedback (through a review). Errors held with high confidence are corrected most readily but are also the most likely to return a week later (abstracts). Refutation texts, which state a misconception, refute it and explain the correct account, beat plain exposition (*g* = 0.41; 0.28 after bias correction; mathematics 0.32 over 5 comparisons; passages under about 1,500 words). A retraction alone "will at most halve" the influence of misinformation; explaining why the error seemed right works best (event narratives, not mathematics). Studying a wrong worked solution beside a right one helped school algebra pupils' conceptual understanding, though in one study only those with good prior knowledge; error-specific remediation was no better than re-teaching in algebra (through a review).

[controlled studies and meta-analyses, expert testimony; school pupils to undergraduates; other: adults reading event narratives; geometry and logic proofs in two tutors (one second-hand, one abstract only); H20 supports showing reasons, not verdicts; P1 supports (normative comparison and praise weaken feedback); H18's "learner chooses" goes against leaving help timing to the learner; H22 sharpens; sources: Wisniewski2020, KlugerDeNisi1996, Shute2007, Butler2007, Mullet2014, KoedingerAleven2007, Stamper2013, McKendree1990, ButterfieldMetcalfe2001, ButlerFazioMarsh2011, Metcalfe2017, SchroederKucera2022, Lewandowsky2012, Booth2013, GrosseRenkl2007, DurkinRJ2012, Sleeman1989]

**For Archē.** After an answer, show the reason, never a comparison or praise. Write hints when a unit is made, release them after an attempt, and do not end the ladder in the full answer. Ask for confidence with answers and re-test confident errors after a delay. A tempting false statement can be given an identity and shown refuted beside its true neighbour. When a unit a learner studied is corrected, say what was wrong, why it looked right and what now holds, and re-check later.

**Confidence.** High that the content of feedback matters and that self-focused feedback is weakest; medium on sizes; low for proofs.

### A12. Comparing two cases on a prompt teaches their shared structure; learners rarely compare unprompted; telling the connection first can cost the finding of it

**Found.** Undergraduates asked to compare two cases were more than twice as likely to transfer the principle (48% against 19%, 128 students) as those who studied the same cases one after the other, though they "cannot be counted on to spontaneously draw appropriate comparisons" even with the cases on consecutive pages. Two cases gave no advantage over one unless they were compared. Pooled across 57 experiments, comparison helped (*d* = 0.60); against the fair control, the same cases studied in turn, *d* = 0.37 (a table flagged as low in power); in mathematics *d* = 0.23 over nine experiments; far transfer 0.34. It helped most when learners looked for similarities and the principle was given afterwards. Noticing lags applying: about 30% of people solved a problem by analogy without a hint against about 75% with one; learners with good written schemas usually transferred unhinted. Self-reported reminding hardly differed between conditions that differed in transfer. In school algebra, comparing two methods built flexibility, but pupils who knew neither method did worse with it unless lessons were slowed and supported, and a year-long classroom trial found no main effect. Pupils told the principle and the cross-domain mapping first transferred less (*d* = 0.33 at 21 days) than pupils who invented with the same contrasting cases and were told afterwards. Interleaving instances of different categories helps learners tell similar categories apart (*g* = 0.42, 0.29 after bias correction); in mathematics *g* = 0.34 with high spread, the effect only when items followed immediately, and the meta-analysts "reluctant to recommend" it for mathematical tasks. A definition taught with sets of varied examples, each paired with a matched non-example differing in one defining feature, beat the definition alone (fourth-graders, one concept).

[controlled studies and meta-analyses, expert testimony; undergraduates, other: management consultants, school pupils aged about 9 to 14 (often in pairs); stories, negotiation cases, algebra, physics ratios, pictures; no proofs; H1's third leg sharpens (matched non-examples and contrast give a test); H3 sharpens and partly goes against: a list of where else a technique appears, only shown, resembles the condition that transferred least, and telling first cost transfer; H5, H6, H9 support at modest size; H17 sharpens; P6 sharpens; sources: Gentner2003, Gentner2009, AlfieriComparison2011, Alfieri2013, Gick1983, Durkin2017, RJStarDurkin2009, Schwartz2011, Brunmair2019, CarvalhoGoldstone2015, KlausmeierFeldman1973, TennysonBoutwell1973, KornellBjork2008]

**For Archē.** Two proofs or two contexts placed side by side are not enough: the learner must be asked what corresponds to what, and the principle stated afterwards. A second proof in a first lesson is supported where the learner already holds one, or with heavy support. Unprompted noticing can be measured by an item whose technique is not named, scored before any hint and again after one. Near neighbours alike across the boundary are best placed next to each other. For H3, the evidence favours showing "where else" after an attempt to find it, not before.

**Confidence.** High that prompted comparison beats separate study for this material; medium on direction in mathematics; low on size and for proofs.

### A13. Practising parts apart fails when the parts run together in the whole task; the evidence for whole-task design is weaker than its headline; the one proof study found no difference

**Found.** In a meta-analysis of 37 transfer studies (abstract only), practising parts separately "generally produced negative transfer when the parts were performed concurrently in the whole transfer task but not when the parts were performed in sequence", whole-task practice with shifting emphasis worked, and experienced learners gained less or lost more. A meta-analysis of 12 whole-task courses reports *d* = 0.79, but none was randomised, three had one group only, the comparisons were mostly with ordinary teaching, and the model tested itself includes separate practice of routine parts; one two-hour spreadsheet study is the whole evidence of whole against part. In the one proof study (45 self-selected mathematics undergraduates, three days of real analysis), introducing four proof supports one after another or together made no difference (*F* = 0.14, power only for large effects), and proof skill fell in both arms. Knowledge of which method a cue calls for rose more in the concurrent arm, on a scale built for the study (pilot reliability 0.58). A median-split result favouring weaker students is open to regression to the mean.

[controlled studies (meta-analysis, abstract only), observation (a meta-analysis of non-randomised studies), quasi-experiment; other: trainees on training tasks; mostly young adults in higher education; undergraduates in mathematics (proofs, the one proof study); H3 and H4 sharpen; H20 silent; sources: Wickens2013, Healy2014, Anderson1996, Costa2022, Lim2009, Sommerhoff2021]

**For Archē.** Whether a technique is a part that runs concurrently with the rest of a proof is the crux, and nothing has tested it. Choosing a technique interleaves with the content of the proof; the bookkeeping inside a technique often runs as a block. Drills apart from proofs are safest for those blocks. The ticket's question (should technique practice come before, beside or after whole proofs as expertise grows) is answered in section 4.2.

**Confidence.** Medium on the pattern for training tasks; low on how it maps to proofs.

### A14. Transfer tracks shared elements and fails mainly at recognition; no study was found of a proof technique practised in one area and tested in another

**Found.** Transfer between tasks is a function of the cognitive elements they share (expert testimony, citing older experiments). Far transfer from general training (chess, music, working memory) is about nil once placebo effects are controlled (*d* = 0.03 and 0.05), while near transfer is robust. Transfer fails mainly because learners do not recognise that a new problem shares structure with an old one: arithmetic-progression learners recognised isomorphic physics problems, physics learners almost never did the reverse; a hint that an earlier problem is relevant raised solution rates greatly. Teaching named strategies explicitly helped on similar but not identical problems (abstract only). Varied worked examples helped transfer within one method (abstract only). Experts in geometry proofs plan at the level of key steps and skip the rest; overt step-skipping turns into composed steps with practice (abstracts only). The amount of deliberate practice explained 4% of performance in education (abstract only). Mathematics undergraduates who heard an excellent real-analysis lecture took away its calculations and none of the ideas the lecturer meant to convey, even when asked about a "toolbox" for proving things small.

[controlled studies and meta-analyses, expert testimony, observation; school pupils, high-school and college students, undergraduates in mathematics (one lecture, six students); no proof-technique transfer studies; H3 supports the bet that a technique is the unit that carries across areas, in theory only; H3's "no learner has to think of asking" sharpens: the pointer does the work learners fail to do, so transfer after a pointer is not unprompted transfer; H20 sharpens; sources: Anderson1996, SalaGobet2017, Perkins1992, Bassok1989, Gick1983, Schoenfeld1979, Paas1994, Koedinger1990, Blessing1996, Macnamara2014, Lew2016]

**For Archē.** Any check on whether a learner transfers a technique must come before the pointer, or it measures the pointer. Meeting one technique in several areas plausibly aids its transfer to further areas. Showing a unit's idea and technique does not mean the learner gets them; they have to be practised and checked.

**Confidence.** Medium on the theory and on the recognition failure; low on its application to proofs, which is untested. "No study found" means a sampled search, not that none exists.

### A15. Text, maps, hypertext and visuals: order matters for newcomers, maps aid recall a little, interactivity adds nothing reliable, and nothing compares separate units with connected prose

**Found.** Studying a ready-made concept map beat studying the same content as text by a small amount (*g* = 0.39 over 29 effects, mostly undergraduates; 0.29 in a later random-effects update), almost always on recall; the authors say there is "insufficient evidence" for transfer, and the effect for high-ability learners was −0.13 (5 studies, not significant). Building a map helped more than reading one, by 0.2 to 0.5 over writing text. Hyperlinked maps added nothing over hyperlinked outlines (*g* = 0.02); interactive and animated maps did not differ from static ones. Animation beat static pictures by *g* = 0.23 overall and not detectably in mathematics (*g* about −0.07, 11 comparisons). In hypertexts of about 4,000 words, undergraduates who knew little understood more when they followed a coherent order; those with some knowledge did as well or better with a less coherent order or one they chose (cells of 11 to 21; partly observational). Secondary pupils scored slightly lower on text-based questions with a networked text than a linear one. A minimal manual taught a word processor 25% faster with better basic skills, but retention and transfer success did not differ. In chemistry undergraduates, practice with diagrams that was not tied to making sense of them lowered learning; with sense-making it helped. The review the ticket names on multiple representations (Rau 2017) could be read only as an abstract, which names the "representation dilemma": students "learn content they do not yet understand from representations they do not yet understand". The studies on how much connecting text a reader needs (text cohesion) could not be opened. The texts studied ran from about 650 to 4,000 words and sessions from 15 minutes to 3 hours.

[controlled studies and meta-analyses, observation; mostly undergraduates (science, psychology, statistics, nursing, chemistry), school pupils aged about 13, undergraduates (software); one proof study (A8); H4 and P5 sharpen: the stored unit and the studied sequence are separate, and order within a sitting is a teaching variable; H14 weak support for knowledgeable learners, against for newcomers; P6 and H17 sharpen: a drawn network helps recall a little and is untested for understanding; H19 and H5 go against expecting a clickable graph or an animation to teach; sources: Nesbit2006, Schroeder2018, Berney2016, Salmeron2005, Salmeron2006, Blom2018, Lazonder1993, CarrollVdM1996, Rau2018CI, Rau2018IS, Rau2017]

**For Archē.** A map of units and connections is a mild aid to recall, not evidence that showing the graph builds understanding of connections. "Draw the connections" is a defensible exercise. An interactive or visual piece should not count as an explanation in its own right; tie it to the text it serves or leave it out. Minimalism's evidence concerns getting started on software, not whether short independent units serve understanding.

**Confidence.** Medium on maps and animation; low on order effects; the most direct evidence on connecting text (O'Reilly and McNamara 2007; Ozuru and others 2009; McNamara and others 1996) and Rau 2017 were not read (flagged).

### A16. Expert knowledge is organised around principles and methods; conceptual and procedural knowledge build each other; knowledge is tracked at a grain fixed by where learners err, and measured continuously

**Found.** Eight physics PhD students sorted problems by the law that solves them, eight undergraduates by surface objects; the experts' schemas carried "explicit conditions for applicability". A repeat with 403 introductory students found the split was a continuum, not two classes. Conceptual and procedural knowledge build each other, no study compared concepts-then-procedures with the reverse, and each should be measured separately, on unfamiliar tasks, with continuous measures, because claims that a learner "had or did not have" a kind of knowledge "became untenable" (review of studies with children). The knowledge-component framework of tutoring research tracks knowledge in components inferred from families of tasks, never from one item, at the grain at which a given population makes errors; success just after instruction is weaker evidence than delayed success. Across 8,776 effects, prior knowledge correlated highly with later knowledge (*r* = 0.53) but not with gains (*r* = −0.06, prediction interval −0.69 to 0.62), except in written instruction, where the link to gains was positive (*r* = 0.22, an exploratory moderator analysis). A 1982 review found methods for checking a prerequisite hierarchy from learners' pass and fail patterns inadequate, though model-based ones promising.

[observation, expert testimony, meta-analysis (mostly correlational); undergraduates and graduate students in physics; school pupils; all ages; no proofs; H1 and H2 support (knowledge organised around use); H3 supports (methods with conditions of use are part of expert knowledge); H17 sharpens; H22 sharpens: a binary "held" mark is the categorical claim this literature abandoned; P5 sharpens: grain depends on learner and library together; P6 sharpens: an edge can be checked against pass and fail patterns; sources: Chi1981, MasonSingh, RJ2015, RJ2001, KLI2012, Simonsmeier2022, Reckase1982]

**For Archē.** Keep raw attempts with facet tags and derive marks from them, rather than one mark per unit. A sort-by-method task needs no judging and discriminates expertise, so it can serve as an exercise for techniques. Archē is written instruction, the one condition in which prior knowledge went with larger gains, so a missing prerequisite should be expected to cost attainment and possibly speed. Learners who pass a dependent unit while failing its recorded prerequisite are evidence against the edge, the item, or the route.

**Confidence.** Medium on the principles; low on carrying them to proofs.

### A17. For a proof, what lasts and what matters is the idea and the method; nothing was found on memory for proofs over months or years, or on validating a learner profile against an outside criterion

**Found.** Nine research mathematicians said they read proofs for ideas useful in their own work, and that understanding a proof is not only knowing how each step follows. A model for assessing proof comprehension built on the same interviews names seven facets, four of them holistic: summarising by high-level ideas, seeing the modular structure, transferring the method (including why it would fail elsewhere), and illustrating with examples; it reports others' argument that testing by reproduction gives "only a superficial view". Memory keeps gist and exact wording as separate traces; wording fades faster; gist also produces confident false memories (review, other material). The key idea of a proof is what lets people write it, but holding it can stop the work before the justification is done (one classroom case, second hand). Performance during learning is an unreliable index of learning; delayed retention, transfer to varied tasks, and readiness to learn the next thing ("preparation for future learning") are named as outside criteria.

[expert testimony (interviews, a framework, reviews), observation (one case); mathematicians (interviews), undergraduates in mathematics (a framework, a classroom case); proofs; the fixed aim (understanding judged by itself, not a score) supports delayed, varied and transfer evidence; H1 and H6 support holistic facets; H22 and P2 sharpen; sources: WeberMejia2011, Mejia2012, Reyna2012, RamanZandieh2009, Raman2003, SoderstromBjork2015, BransfordSchwartz1999, KLI2012]

**For Archē.** "Forgetting a proof that was meant to be rebuilt" may best be defined as losing its idea and method, or the ability to make it valid again, not as losing its text. A proof rebuilt from gist may contain plausible but unjustified steps, so it must be checked for validity, not compared with the original. Several holistic facets have forms that need no judging: choosing the better of two summaries, naming the modules, picking which method would prove a new statement, saying why a method fails elsewhere. None of these proxies has been validated against later regeneration; a small study inside the first prototype could do it.

**Confidence.** Medium that mathematicians value idea and method; low on everything about memory for proofs.

### A18. No source studied the fixed audience, and few used proofs

**Found.** Of roughly 190 sources the nine strands met, none studied adults who study proof-based mathematics for years for its own sake. About ten studies used proofs as the material: self-explanation training and e-Proofs (short proofs; A8), the real-analysis support study (A13), the heuristic worked example for geometry proofs (A9; not read), two proof tutors (A11; one abstract, one second hand), a lecture study and interviews with mathematicians (A14, A17). Most studies lasted one sitting to a few weeks; the decades-long studies concern vocabulary, school algebra, psychology and medicine. The populations closest to the audience are adult former students and four psychologists retraining vocabulary (A4).

[our own inference, from the nine strands' sources; bears on every hypothesis]

**For Archē.** Every rule from this field that Archē adopts is borrowed from other learners and other material. The rules most likely to carry over are those that held across several populations and materials: spacing in direction, the content of feedback, expertise reversal, prompted comparison, the poverty of self-judgement. The rules least likely to carry over without a test are those about proofs specifically.

**Confidence.** High that the gap exists for what was read; the search was sampled, not exhaustive.

## 4. The ticket's own questions

### 4.1 Should the small unit the library stores (H4) also be the unit a learner studies, and does the library need connecting text or long-form routes beside it?

**Answer, our inference from A6, A7, A8, A15.** The evidence separates the stored unit from the studied sequence. What a learner reads in one sitting behaves like a text whose order matters: newcomers to a topic understand less when pieces arrive in an incoherent order (A15). So the studied unit should be a computed sequence, not a single stored unit, and the order of its pieces is a design variable (bears on P5's computed lesson; supports it). Connecting help raises learning for newcomers and lowers it for the knowledgeable (A7), so a computed route should carry connecting text by default for unfamiliar material and drop it as the profile shows knowledge. Pre-digested explanation of a proof cost retention (A8), so connecting text should not do the learner's integrating. Nothing tested a library of separately written units against connected prose, and the direct studies of connecting text could not be opened. Whether connecting text must be written per route or can be generated is open (P3). **Confidence:** low.

### 4.2 Should practice of a technique apart from whole proofs (H3) come before, beside or after whole proofs as expertise grows?

**Answer, our inference from A7, A13.** No study tested technique drills on proofs, and none tested "after". From other material: isolated presentation helps learners new to the topic and stops helping or harms those who know it (A7); parts practised separately transfer badly when they run concurrently in the whole (A13); the whole-task model keeps drill of routine parts beside whole tasks (A13). The reading most consistent with this is *beside*, with isolation first only for newcomers, and drills kept to the routine blocks inside a technique, not to choosing it. The one proof study found no difference between introducing supports one after another or together. **Confidence:** low.

### 4.3 Should free choice of order (H14) widen as the profile shows knowledge of an area?

**Answer, from A6, A15.** The direction is weakly supported: learners with more knowledge judge their state better and do as well choosing their own order, and sequence control is the kind that generally does no harm. The average effect of control on knowledge is nil, and the moderator rests on a handbook abstract, one study known second hand and observational hypertext data. What the evidence does support is not restricting choice but a computed default order or shortlist with free override, which matters most for newcomers. No threshold is known. **Confidence:** low.

### 4.4 Retention over years and decades

See A4. *How much survives:* much is lost in the first three to six years, then decline slows; on recognition tests a lot seems to survive, on recall far less. *Depth of original learning:* raises the level kept, not the rate of loss, within the evidence available. *Revisiting:* spaced relearning at gaps of one to two months, and later courses that use the material, go with retention that lasts years. *Whether adults know what they still know:* they under-report what they keep and over-report their past attainment; relearning speed tells more than either self-report or a recall test.

### 4.5 Multiple representations, and what holds for undergraduates

See A15. Rau 2017 could be read only as an abstract (flagged). For undergraduates, one randomised study of chemistry diagrams found that fluency practice alone lowered learning and helped only combined with sense-making; whether the benefit needs prior knowledge is contested between two studies by the same group. Animation did not help in mathematics. Our inference: a representation should be shipped with explicit links to the statement it represents, and conversion between representations is a candidate exercise that needs no judging (the exercises design question and field O carry the rest).

### 4.6 H18 against the productive-failure literature

See A10. The literature supports "find before being shown" for conceptual outcomes, by about a third of a standard deviation, provided the showing follows and works on the attempt. It goes against any reading of H18 in which a learner is left to find a result without ever being shown. It says nothing about which theorems suit an attempt, and its studies are of school concepts, mostly taught by teachers.

### 4.7 Does practising a proof technique in one area transfer to another, as H3 and H20 assume?

See A14. No direct evidence was found. Theory predicts transfer where the technique itself is the shared element, and warns that general "proof skill" training will not spread. Transfer fails mainly at recognition; a pointer, two compared analogues, varied practice and explicit naming help. H3's "shows where else its techniques appear" is the pointer that works, but it does not show that the learner would transfer unaided, and telling first can cost the finding (A12). H20's "notices what the learner leans on" needs a check made before any pointer.

### 4.8 What the person opposite the learner does, and what stands in

Across the strands, the person opposite does five jobs. (1) *Chooses what to compare and when to tell* (A10, A12): in the strongest classroom studies a teacher built the teaching on pupils' attempts and led discussion; pupils often worked in pairs. Written contrasting cases and printed prompts to align stood in for part of this; the year-long trial without strong teacher uptake found no effect. (2) *Judges and explains errors* (A2, A11): instructors marked open answers and gave corrective feedback; automatic marking stands in for procedures, nothing read stands in for judging a reconstructed proof. (3) *Decides when to withdraw help* (A7, A9): fast probes in adaptive tutorials stood in. (4) *Supplies the standard for self-judgement* (A5): standards shown at the moment of judging partly stand in; feedback alone did not build the learner's own standard. (5) *Maintains old knowledge* (A4): later courses that used earlier material did this; self-run spaced retrieval stood in for four psychologists. Spoken line-by-line commentary, the nearest stand-in for a lecturer's voice on a proof, did not help retention (A8). Nothing read stands in for someone who asks the learner a follow-up question that depends on their answer. This is for the design question R (#33) to weigh.

## 5. The case study's questions for field A

The case study routed 47 questions to field A, five of them blocking (Q32, Q44, Q77, Q78, Q108). "Answers" means the field settles the question for the material studied; "in part" means it bears on some options or narrows them; "does not bear" means nothing read touches it. Every verdict is for other learners and material; none is settled for proofs.

| Q | Question (short) | Verdict | Evidence and what it suggests |
|---|---|---|---|
| Q04 | When a small fact is a unit of its own | in part (weak) | No rule for granularity was tested. The tutoring literature fixes grain empirically by where a population errs, so grain is a property of learner and library together (A16). |
| Q07 | What a tempting false statement is in the library | in part | Refutation texts beat exposition (A11); a wrong solution beside a right one helped pupils with prior knowledge. Supports giving it an identity and showing it refuted next to its true neighbour; which storage option is the owner's ruling. |
| Q26 | Any proof as first meeting with a technique, or designated introductions | in part | Isolated presentation helps newcomers and not the knowledgeable (A7); naming the technique at first meeting helps recognition (A14). Favours a designated introduction offered by the profile, not a hard prerequisite. |
| Q28 | When a step may be collapsed, and what a collapsed step shows | in part | Step-skipping is a normal product of practice; geometry experts plan at key steps (A14). Asking for the omitted step is a cheap probe of composition against bluff; untested on proofs. |
| **Q32** | Evidence that a learner sees a connection, not translating with a dictionary | in part | Studies of analogy separate noticing from applying: an unhinted attempt scored before a hint, then again after; and a scored written statement of what two cases share (A12). Self-reported reminding is insensitive (A12). Favours an unnamed item scored before any hint; nothing used proofs. |
| **Q44** | Which proof first, and one or several in a first lesson | in part | Comparing two methods helped once one was held and hurt novices unless supported; comparison needs a prompt and the principle after (A12). Nothing bears on which single proof comes first. |
| Q45 | What route choice optimises | in part (rationale) | Transfer scales with shared components (A14), which supports valuing what a route leaves behind; no measure is given. |
| Q52 | Which results to find oneself, for how long, what counts as finding | in part | Attempt-first helps conceptual outcomes when a showing follows (A10). No duration for an adult alone, no rule for choosing results; an unsuccessful attempt should not count against the learner (our inference). |
| Q53 | Thickening against extending; the "recommended band" | does not bear | Nothing read defines the split. Spaced re-use is how thickening helps retention (A1, A4), but that does not set a band. |
| Q54 | Is "the lesson on a theorem" a thing | in part | Order within a sitting changes understanding, connecting help depends on what is held, more presentational help cost retention (A15, A7, A8). Favours a lesson assembled from the profile over one fixed lesson. |
| Q55 | Concrete cases before or after the theorem | in part (indirect) | The concreteness debate concerns how perceptually rich a representation is, not order. The nearest results favour cases first, two not one, with the general statement after comparison (A12). |
| Q56 | Failed naive argument before or after the proof | in part | Own attempt first, then a showing that meets it (A10); wrong beside right helps those with prior knowledge (A11). The fear that the wrong argument is what is remembered is not supported in school algebra. |
| Q59 | Which explanation first | does not bear | No source compared explanations of one statement. Expertise reversal suggests the more guided one for a reader with no profile (A7), untested. |
| Q61 | What a worked example of a proof is | in part | The one design for proofs works the finding of the proof (A9). On that model a proof that computes nothing still has one. |
| Q66 | Figures and interactive pieces | in part | Animation adds nothing detectable in mathematics; interactive maps no better than static; diagram practice without sense-making lowered learning (A15). Tie a visual to the text it serves, or do not ship it. Whether a metric picture strengthens a misreading of compactness needs a prototype. |
| Q67 | Repeats before varying; non-instances; spacing of technique practice | in part | Spacing across sessions, not massed repetition (A1); interleave instances that need different techniques after a short first block (A12, A1). No source sets the number of repeats or covers proofs. |
| Q68 | How to spend the unseen instances of a technique | in part | Every probe teaches (A3); repeated or congruent items inflate success (A2). Instances held back for measurement are worth more as evidence than any re-used item. No split is set. |
| **Q77** | What "stated confidence" is and what makes it truthful | in part | Learners' own judgements are fluency-driven and blind to forgetting (A5, A4), so stated confidence should be the system's estimate. Only a probability on a stated reference class of items and delay can be checked against later success (our inference). No method for one learner's cold start. |
| **Q78** | Are system-chosen probes "ordinary work"; can protection be implicit | in part | In effect a probe is practice (A3). Implicit review through related practice is weak in experiments (*d* = 0.16, A2) but later courses that used school algebra went with decades of retention (A4, second hand). Whether probes count as ordinary work is the owner's ruling. |
| Q79 | Grain of a profile entry; rule for "held" | in part | Components inferred from families of tasks; grain set by errors; continuous, not binary; proof facets named (A16, A17). Favours raw attempts with facet tags and derived marks. No combination rule. |
| Q82 | What is protected for a proof | in part | Idea and method over text; gist outlasts wording and misleads; generated solutions are kept better (A17, A10). Supports regenerability checked for validity, with holistic facets as cheaper proxies; no proxy validated. |
| Q83 | When a unit enters the protected set; schedule | in part | Not after a single reading; after one unaided success with spaced relearning (classroom support for concepts); gaps of days to weeks lengthening with target retention (A1, A2). Equal counts of successes do not mean equal retention. |
| Q84 | How confidence in old evidence falls, facet by facet | in part | Steep early loss then slow; names faster than concepts; relations early; probe-dependent; savings the sensitive measure (A4). Contradicts one curve borrowed from facts. No curve for statements, proofs or techniques. |
| Q86 | Is practice the same stream as measurement | answers (direction) | Format and cueing change what an attempt measures, and every probe teaches (A3): one stream, with each attempt marked by format, cue level and timing, cued and massed attempts counting less. The weights are not known. |
| Q90 | May self-assessment move a profile entry beyond "reported" | in part | Against it as evidence: felt understanding near chance, standards reduce over-credit but leave some, stakes inflate (A5). For it as practice and as a measure of calibration. |
| Q91 | Are time taken and hints evidence | in part | Response speed indexes strength for simple items and improved an adaptive schedule; fluency misleads when the later demand differs; tutors read a hint request as lower mastery (A5, A11). Relearning time is the most sensitive probe of old knowledge (A4). Store both; use within one item kind and one learner's history. |
| Q92 | What a learner is told when something studied is corrected | in part | A retraction alone rarely removes the error; say why it looked right (A11). Not from mathematics. |
| **Q108** | Outside criterion for validating the profile | in part | Named criteria: delayed retention, transfer to varied tasks, preparation for future learning (A17); acquisition performance and same-test reuse inflate the picture (A3, A16). No source validated a learner profile against an outside criterion; choosing one is an owner ruling. |
| Q112 | Target-down study: read the target first, or order prerequisites | does not bear (main choice) | No source compares the two. Newcomers need a coherent order and judge their state poorly (A15, A5). A proof read above unproved lemmas will feel understood, so record "read" with debts (our inference). |
| Q113 | Test for "near neighbour" | in part | A matched non-example changes one defining feature and keeps the rest (A12); contrast pays when items are alike across the boundary. Nothing says who builds the set or when it is complete. |
| Q114 | Neighbours at first meeting or later | in part | Contrast between alike categories helps when juxtaposed (A12); matched non-examples were taught with the definition from the start; novices did worse with immediate method comparison in one study. |
| Q117 | Default work on a first-met proof; when "read" becomes "produced" | in part | Generic self-explanation training beats untrained reading; commentary cost retention; example-first for procedures, problem-first for concepts (A8, A9, A10). Nothing licenses "produced" without a production task. |
| Q118 | Help for a learner stuck alone | in part | Hints raised persistence in a logic-proof tutor; learners misuse on-demand help; hint ladders should not end in the answer (A11). Hints written at authoring fit P3. |
| Q119 | Record a false belief as its own entry | in part | Confident errors recur, so record belief with confidence and re-test (A11); against: error-specific remediation was no better than re-teaching in algebra. No test of option design. |
| Q134 | How many examples per role, which first, empty cases | in part | A definition with three matched example sets beat the definition alone; sets ordered easy to hard; two analogues beat one (A12). Nothing on empty or one-point cases. |
| Q138 | Kinds of sitting | does not bear | — |
| Q139 | How much new in one lesson | in part (negative) | No numeric cap anywhere; load is relative to the learner's schemas (A7). A fixed "one technique" cap has no basis. |
| Q140 | Explanation before, after or beside the proof | in part | Prompt timing made no detectable difference; explanation beside the proof lowered effort and retention; amount and order should be computed per learner (A8, A7). |
| Q144 | Record reading, being shown, being told | in part | Visible reading is an unreliable sign of learning (A8); adaptive fading needs to know what was shown (A9). Favours an exposure log kept apart from the profile, with probes as evidence (our inference). |
| Q146 | When a definition or example is within reach; a first lesson on one | in part (weak) | For children and simple concepts, a definition with matched example sets did best (A12). Nothing on university definitions. |
| Q147 | What is shown after an answer, and when | in part | Show the reason; never comparison or praise; timing contested; learners prefer immediate feedback even when delay helped (A11). |
| Q149 | When a prerequisite recorded as held is not held | in part | Prior knowledge predicts standing, not gains, except in written instruction (A16). Pass-and-fail patterns can test the edge itself. None of the case study's three options was tested with self-directed adults. |
| Q154 | Lesson computed once or piece by piece | does not bear | Only an inference: what was read earlier in a sitting changes what a later piece yields (A15). |
| Q159 | Commentary on a proof or generic prompts | in part | Generic training beat untrained reading; commentary matched plain text and was retained worse; prompts beat written explanations by less than they beat nothing; explanations become redundant with expertise (A8, A7). |
| Q163 | May review repeat an item; how much a repeat counts | in part | Repeats inflate success and transfer little; mathematics studies use fresh variants (A2). Supports variants with one proved key, with repeats counted at a discount. |

**The claims the case study leaned on from memory** (its section 8.5, rows routed to A), as they stand after this survey:

| Claim | Verdict here |
|---|---|
| Worked examples, then fading | Supported for procedures; the pace should follow prior knowledge; untested for proofs (A9). |
| Backward fading first | Supported for near transfer (abstract only); untested for proofs (A9). |
| Expertise reversal | Supported across materials (A7). |
| Productive failure | Supported for conceptual outcomes with a showing that builds on attempts (A10). |
| Concrete first or abstract better | Not settled; the debate is about representation, not order (A12). |
| Self-explanation aids proof reading | Supported for short proofs and comprehension (A8). |
| Wrong examples remembered or helpful | Helpful for pupils with prior knowledge; not remembered wrongly in algebra (A11). |
| Several proofs deepen | Comparison helps when one method is held and a prompt asks for alignment (A12). |
| Widening gaps | Not supported; spacing with gaps that grow with the retention target is (A1). |
| Testing beats restudy | Yes for prose and facts; disputed for complex material (A2). |
| Interleaving aids choosing | Yes for pupils choosing strategies (with spacing bundled in); small and variable for mathematics (A1, A12). |
| Varied practice transfers | Varying within one method helped (abstract only) (A14). |
| Relearning savings | Yes, even after decades, for vocabulary (A4). |
| Self-judgement poor | Yes (A5). |
| Recognising overstates producing | Yes (A3). |
| A fluent learner regenerates a proof, not recites it | No direct evidence; generated solutions are kept better, and mathematicians value idea and method (A10, A17). |
| Reading a proof may be passive | A behavioural classification, untested as a ranking; how a proof is read can be trained (A8). |

## 6. What the evidence says about each hypothesis

Only hypotheses this field bears on are listed. "Sharpens" means the evidence says how the hypothesis must be made precise; "against" means the evidence goes against it as worded.

| Hypothesis | Verdict | Findings |
|---|---|---|
| H1 (fluency, connections, near neighbours) | Sharpens: the third leg has a tested form (matched non-examples, contrast), and "sees a connection" has an instrument (unhinted, then hinted). | A12, A16, A17 |
| H2 (depth as concentrated breadth) | Weak support: expert knowledge is organised around principles with conditions of use. | A16 |
| H3 (techniques understood like theorems; every proof shows where else its techniques appear) | Sharpens, and partly against the second clause: showing "where else" is the pointer that makes transfer work, but shown alone it resembles the condition that transferred least, and telling first cost transfer. The learner must compare or attempt. Transfer of a technique between areas is untested. | A12, A13, A14 |
| H4 (small units) | Sharpens: storing small units is not challenged, but the studied unit is a computed sequence whose order and connecting help matter. | A7, A15, 4.1 |
| H5 (many proofs, many explanations) | Sharpens: a second proof helps when one is held and the two are compared on a prompt; explanations written per proof did not help. | A8, A12 |
| H13 (no courses; a subject lived with for years) | Supports in spirit: retention over years goes with spaced re-use. | A4 |
| H14 (any unit at any time) | Weak support for free order; newcomers to an area need a coherent default. | A6, A15, 4.3 |
| H15 (unlocking when fully intelligible) | Against a felt "fully intelligible" as the test; within reach depends on the learner's schemas. | A5, A7 |
| H16 (computed curricula; Math Academy's principles) | Sharpens: those principles rest on procedures and words; several (widening gaps, massed fluency first) are not supported as stated. | A1, A2, A18 |
| H17 (progress on connections; thicken before extend) | Supports thickening through spaced re-use, not massed repetition; one test found relations between concepts not more durable than concepts. | A1, A4, A16 |
| H18 (find for oneself first) | Supports with conditions: a showing must follow and meet the attempt; against leaving the learner unshown; silent on which theorems. | A10, 4.6 |
| H19 (time in Archē; learner can always choose) | Sharpens: learners' own choices of what to review are fluency-driven; a computed shortlist with override is supported. | A5, A6 |
| H20 (check proofs, recognise techniques, widen repertoire) | Mostly silent; feedback should give reasons; noticing what the learner leans on needs checks before any pointer. | A11, A14 |
| H22 (faithful profile with stated confidence) | Sharpens heavily: self-report is weak in both directions; evidence depends on the probe; continuous, facet-level marks; acquisition performance misleads. | A3, A4, A5, A16, A17 |
| H23 (prevent un-learning first) | Supports in direction; implicit review through later use is plausible for school mathematics, weak in experiments, untested for proofs. | A1, A2, A4 |
| P1 (no points or comparison) | Supports: normative comparison and praise weaken feedback. | A11 |
| P2 (profile from ordinary work) | Sharpens, partly against: probes are practice; ordinary work during acquisition is the least reliable signal unless it includes delayed, varied items. | A3, A5, A17 |
| P3 (AI spent at authoring) | Sharpens: generic support written once helped; commentary written per proof did not; hints can be written at authoring. Whether a showing written in advance can meet a learner's attempt is untested. | A8, A10, A11 |
| P5 (one kind per unit; lesson computed) | Supports the computed lesson; attached help must be withdrawn as knowledge grows. | A7, A8, A15 |
| P6 (checkable reasons on connections) | Sharpens: an edge can be checked against learners' pass and fail patterns. | A16 |

H6–H12, H21, H24–H27 and P4, P7–P9: this field does not bear on them, or bears too weakly to state.

## 7. What was left out, and follow-ups

**Not covered, by choice of scope.** The ageing of memory and cognition; sleep and consolidation; motivation and habit (field I); the neuroscience of learning; second-language acquisition; collaborative learning in depth (design question R); learner modelling as statistics (field G); proof-specific reading and writing studies (field B); how steeply to abstract (field O).

**Sources that matter and could not be read (for the owner to fetch).**

- Bahrick and Hall 1991, the lifetime study of school mathematics: the ticket required it in full; no open copy. Its findings here come from its author's interview and a reviewer.
- Karich and others 2014; Carolan and others 2014; Landers and Reddock 2017; the learner-control chapter of the Cambridge Handbook of Multimedia Learning: the ticket required them in full; abstracts only.
- Rau 2017 (multiple representations): abstract only.
- Bahrick 1984; Semb and Ellis 1994; Custers 2010; Hansen and others 2002: abstracts only.
- O'Reilly and McNamara 2007; Ozuru and others 2009; McNamara and others 1996: the direct tests of connecting text.
- Wickens and others 2013 (part-task meta-analysis): abstract only.
- Reiss and others 2008; Hilbert and others 2008: the only studies of worked examples of proofs.
- Alfieri and others 2013; Rittle-Johnson, Star and Durkin 2009 and 2012: comparison in mathematics, and the conflicting novice results behind Q44.
- Yeo and Fazio 2019; Hopkins and others 2016; Lyle and others 2020; Cepeda and others 2008: retrieval and spacing in mathematics.
- Kapur 2014; Loibl and others 2017; Große and Renkl 2007; Stamper and others 2013; Metcalfe 2017: productive failure, errors, and the logic-proof tutor.
- Raman 2003; Morris, Bransford and Franks 1977; Ericsson and Kintsch 1995; Kintsch 1994; Weber 2001; Kulik and others 1990.

**Proposed follow-ups.**

1. *A prototype study inside the first prototype*: the same learners take holistic proof-comprehension items (A17) and an unaided reconstruction of the proof a month later, to see whether the cheap items predict regeneration. This answers Q82 and Q108 in part, and no literature will.
2. *Delayed proof reconstruction against rereading*, with feedback, for adults: the missing test of A2 for proofs.
3. *Attempt-then-show against show-first, with and without the naive argument refuted*, for adults studying a proof alone: A10 and Q56 for Archē's setting.
4. *Read the flagged full texts* above, starting with the four learner-control meta-analyses, Bahrick and Hall 1991, and the connecting-text studies, which bear on the three questions of section 4.
5. *For field B*: studies of proof retention, delayed proof construction, and proof-technique transfer between areas, which this field did not find (A14, A17).
6. *For field G*: response-time learner models, methods for checking a prerequisite structure from data (A16), and confidence-based marking.

## 8. Objections and answers

*To be written after the attack.*

## 9. Sources and how they were read

*Being compiled from the nine strands' manifests; to be inserted before the attack.*

## 10. How the report was made

*Partly drafted; completed at the end.*

- **Phases.** Orientation (the main session read the brief, the vision statement, the index and the relevant parts of the two pilot reports, and extracted the 47 field-A questions). Sweep: one Workflow run of nine agents (strands S1–S9), at most four at once, each searching, downloading, reading and writing notes and a manifest. Draft: written by the main session from the nine sets of notes.
- **Reading.** Agents downloaded PDFs and pages with curl and read text extracted with pdftotext or Python. Scanned papers were read as page images. Open copies were found mainly through the OpenAlex, Semantic Scholar, Europe PMC and ERIC indexes and author pages; doi.org, ResearchGate, and several publishers (Springer, Wiley, SAGE, Taylor & Francis, ScienceDirect, APA) returned challenge pages or refusals, which is why many key papers are abstract only.
- **Searches.** The nine strands used about 50 web searches in all (3 to 9 each). No search was refused. One fetch-tool call was refused (403), and one curl call with a browser user-agent was refused by the session's own permission check; neither was retried.
