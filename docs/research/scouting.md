# Scouting report: fields missing from the list

Ticket #10, first research wave. Written on 29 and 30 November 2026 by an unattended session. The report proposes; the owner decides.

**How to read it.** Sections 1, 2 and 4 are what the owner needs. Sections 3, 5 and 6 are the record behind them, and section 7 says how the work was done and where it is weak.

## 1. Summary for the owner

**What was done.** Fourteen scouts returned 109 candidates; each of 22 clusters was re-read, attacked, and attacked again in a refutation pass (section 7).

**Findings.**

1. **No candidate needs a field report of its own, but most are missing from the letters as worded.** Their literature sits inside A to P, but a report written from a letter's wording would probably pass it over. *What it means:* 26 sentences amend the briefs of ten letters and of the design question on exercises (section 4). They change the list, so they go to the owner for veto with R, before the field reports start. *Confidence:* medium in the findings; low to medium in each coverage judgment, most checked only at snippet level.
2. **One question has no owner, and is proposed as addition R, a design question: what must stand in for a teacher and peers?** The hypotheses assume a learner with no teacher or partner, but none says so, so no report would test it. Short-term evidence suggests a small gap: step-by-step computer tutors came close to human tutors on problem solving, and talking with a partner has never been tested systematically against explaining to oneself. Nothing measures persistence over years, or what written work alone can show. *Confidence:* low. We suggest the owner state the assumption as a hypothesis.
3. **A second question, whether the unit the library stores should be the unit a learner studies (Q), is not added.** H4 and H14 already put it before every report; it goes into A's brief and to the first synthesis. The evidence is mixed and none is about proofs.
4. **Three findings sharpen hypotheses.**
   - **H11** is under-specified. On Mathlib's compiler graph the most depended-on declarations are Lean plumbing (one unreviewed preprint), and no measure of importance has been checked against a human list. *Confidence:* low to medium.
   - **H15.** Readers rank their own understanding of texts just read poorly (0.18 in a meta-analysis of 115 mostly laboratory studies, none on proofs), so a self-judged "fully intelligible" is weak evidence. *Confidence:* medium for the result, low for proofs.
   - **H10 and H20.** In one benchmark all seven AI judges passed 38% to 75% of proofs that experts had failed. Editors say referees of research papers rarely check line by line; that this carries over to textbook-level units is our inference. A "reviewed" state should say what was checked. *Confidence:* medium.

**What stays unknown.** No study of the fixed audience was found: adults who study proof-based mathematics for years for its own sake. Almost nothing used proofs or lasted beyond weeks. Five sources were read in full. 22 minor candidates were judged from scouts' notes; books and non-English work were not read.

**Ideas that had not been considered.**

- A sampling rule for the profile: how many varied tasks, on how many occasions, before anything is claimed.
- A prompt to compare two proofs (H5 and H20 show other proofs but ask for no comparison).
- Sorting and matching trials as exercises that need no judging.
- Defending a written solution to a questioner, which the Moscow problem-sheet teachers call the substance of their method.
- "Self-directed adults" as a fourth population in every report's grading.
- Stating the solitary-learner assumption as a hypothesis, so that reports test it.

## 2. Fields added

**No field is added in the strict sense.** The ticket's test has two parts: a field must pass the inclusion test, and it must be missing from the list. We applied a third test of our own as well: whether there is enough for a report of its own. Every candidate with findings either sits in an existing letter's literature or is too thin for a report. Where a letter as worded would pass a topic over, we amend the letter (section 4); those amendments are changes to the list and are offered for veto in the same way.

One question is different. It cuts across letters and rests on an assumption no hypothesis states, so neither a report nor a synthesis would be prompted to test it. It is proposed as R, a design question, which is one of the four kinds of report the vision statement names.

### R. What must stand in for a teacher and peers (a design question)

**Scope.** What a learner who works alone with a written library and a machine checker goes without, compared with one who also has a teacher, a partner or a group; and which stand-ins have evidence behind them.

**Why it passes the inclusion test.** It bears on "how it is practised" and "how understanding is measured". Three decisions could change:

- whether explaining a proof to a listener who answers back is a core form of practice, beside entering a proof for checking (H20);
- whether the profile may claim understanding from written work alone, or needs the follow-up question that depends on the learner's answer (H22, and the proposal that the profile is drawn only from ordinary work);
- whether any human role must be built in from the start, not deferred (H24).

**Hypotheses it bears on.** H18, H19, H20, H22, H24; also H5 and H17.

**Why no letter owns it.** Each of the three decisions touches a stated line (H20, H22 with the proposal on ordinary work, H24), so findings can be collected against them. What is unstated is the assumption behind all three, that a learner needs no teacher or partner. The pieces of evidence sit in A (controlled comparisons), B (proof courses), C (traditions), G (oral examination), H (an AI partner), I (keeping going) and J (coaching), but no one report is asked to weigh the assumption whole. The synthesis loop stops when no verdict on a hypothesis changes, so an unstated assumption can pass through it untouched; the critic agent at the end might catch it, or might not.

**Findings, as they stand after challenge and refutation.**

- **Tutoring.** In one review's table, seen only in its author's slides, human tutoring is 0.79 standard deviations above no tutoring (10 comparisons), computer tutoring that responds at each step 0.76 (28), at each substep 0.40 (26), and on final answers only 0.31 (165). Human over step-level is 0.21, with 3 of 10 comparisons reliable. Which row fits a learner with a proof checker is not established. A step-level tutor knows the expected steps and hints at each one; a checker that accepts or rejects a finished proof does not. The tasks were problem solving, not proof. *[review of controlled studies, known through its author's slides; other: learners in the reviewed studies, levels not checked; H20; sources: VanLehnSlides, VanLehn2011]*
- **Dialogue.** Whether talking with a partner beats explaining alone has had no systematic test. The best-known framework predicts that it does, and cites single studies in its favour, among them pairs against solo learners on in-task measures only. A 2023 commentary says the ordering has never been evaluated systematically and that the strongest study offered (42 engineering undergraduates) found a negligible difference between the two. *[expert testimony about controlled studies; undergraduates; H19, H20; sources: ChiWylie2014, Thurn2023]*
- **Explaining to oneself.** About 20 minutes of self-explanation training, done alone, improved comprehension of a given proof (d = 0.95 with 76 undergraduates; 0.41 and 0.35 in a first-year calculus lecture, at most 20 days later). The comparison is with untrained solitary reading; no condition had a listener or teacher. It shows a stand-in exists, not what it stands in for. One group; no independent repeat found. *[controlled study; undergraduates; H19, H20; source: Hodds2014]*
- **Groups.** When the same computer-based task is done in a small group or alone, the gain on tests taken individually is small: 0.15 standard deviations across 178 comparisons from 100 studies (105 favoured the group, 15 were level, 58 favoured working alone). In university science and mathematics, small groups beat ordinary course teaching by d = 0.51 for achievement and d = 0.46 for persistence through courses (9 studies, 2,014 students). Persistence there means staying enrolled, not years of voluntary study, but it is the only persistence figure we have and it favours company. *[controlled study; school pupils to adult trainees, and undergraduates; H19, H24; sources: Lou2001, Springer1999]*
- **Coaching.** Among 377 tournament chess players, hours of serious study predicted peak rating most strongly in the simple model (0.45), with private instruction at 0.20 and group instruction at 0.13. With books owned and starting age added, study fell to 0.30 beside books at 0.32, private instruction stayed reliable at 0.16, and group instruction fell to 0.02. Recollections; association only. *[observation; other: tournament chess players; H19, H20; source: Burgoyne2019]*
- **Testimony.** In the Moscow problem-sheet course, whose teachers call the sheets "only the outer frame", the substance is the one-to-one defence of each solution. Interview studies from about 1970 to 1980 report that adults learning without a course are seldom truly alone; one study of 25 adults chosen because they succeeded says they built networks of fellow enthusiasts. *[expert testimony and observation; other: selected school pupils, and adults learning outside courses; H20, H22, H24; sources: Davidovich2008, Tough1971, Brookfield1980]*
- **The audience.** No study was found of adults who study proof-based mathematics for its own sake, alone or with others. *[our own inference, from failed searches]*

Listed in section 5 but not used above: a meta-analysis of learning by teaching (snippet only, so not relied on); a field experiment on social interaction in an online course and a study of study habits in undergraduate mathematics (abstracts only; both should be opened by the R report); a study of oral assessment (carried under 3.1.11); and the costs of groups (lost effort, ideas and recall), which the R report should weigh.

**What the evidence suggests (our own inference).** Nothing here settles the question. For learning within a sitting or a few weeks, the measured gap between a person and a responsive machine is small, and one solitary technique, prompted self-explanation, has support for reading proofs. For whether people keep studying for years without a teacher or partner, and for whether written work alone can show understanding, we found no measured result; the testimony we have says the human part mattered.

**Objections on record, and answers.**

- *The platform is for people who study alone, and H24 already defers peers, so nothing would change.* Not accepted. The fixed audience clause says who the learners are and why they study, not that they study alone. Solitude comes from hypotheses, which research may overturn.
- *No evidence is missing from the list: A's handbooks hold collaborative learning and self-explanation.* Accepted in part. No evidence is missing; the question is. Notes to the letters (below) carry the evidence; only R draws up the list.
- *The likeliest answer is modest, so why spend a report?* The draft said so; the refutation pass showed that the evidence for "modest" is short-term only. Confidence is now low.
- *Timing: the vision statement runs only two design questions in round one.* Accepted as the owner's call. If the owner states the assumption as a hypothesis, R can run as the first follow-up of the first synthesis; if not, it should run in round one, because nothing else would raise it.

**What the brief should say.** Re-read the sources above in full where they are open, and do not treat this section as a survey. Deliver one list: the jobs a teacher or partner does; which of them the library and checker already do; for each of the rest, the stand-in and its evidence; and what only a prototype can settle. Revise it in later rounds from the reports on A, B, C, G, H, I and J.

**Suggested hypothesis, for the owner.** "A learner can reach deep understanding with the library and the desk alone, without a teacher or partner."

**Fallback if vetoed, and useful in any case.** Add to the briefs of A, B, C, G, H, I and J: "The hypotheses assume a learner with no teacher or partner. Report what the person opposite the learner does in your material, and whether anything stands in for them."

**Key sources.** VanLehnSlides, ChiWylie2014, Thurn2023, Hodds2014, Lou2001, Springer1999, Burgoyne2019, Davidovich2008. The full list is in section 5.

### Considered and not added: Q, the unit of study

**The question.** Should the small unit the library stores (H4) also be the unit a learner studies; does the library need connecting text or long-form routes beside its four kinds of unit; and how free should the order of study be (H14)?

**Why it is not added.** The draft proposed it as a design question carved out of A. The refutation pass showed that this does not hold. H4 and H14 are numbered, so every report must name them and each synthesis must rule on them. The proposal that a lesson is computed for each learner already separates the stored unit from the studied one. Three of the five decisions have an owner as the letters are worded: technique apart from whole proofs is J's, comparison of examples is O's, and how a whole proof is read is B's. The vision statement keeps further design questions for the second wave. And no source behind it was read in full. So the question goes into A's brief now (section 4), with sentences for B and J, and is recorded here for the first synthesis to issue as a follow-up once A, B, J and O have reported.

**Findings, as corrected in the refutation pass.** These are leads to be re-read, not a survey.

- **Connecting text.** Adding connecting words and explanations to a short text helps readers who know little about the topic, and this has been repeated. The reverse result, that knowledgeable readers learn more from a sparse text, comes from about 7 children per cell in the 1996 study. In undergraduates it recurred only for less-skilled, high-knowledge readers on questions about the text itself (143 students), while skilled readers did better with the more connected text. Every study rewords one text of about a thousand words; none compares connected prose with separately written units. *[controlled study; school pupils aged 10 to 15, and undergraduates; H4, H5, H14; sources: McNamara1996, OReilly2007, Ozuru2009]*
- **Reading order.** In a hypertext of 24 pieces (41 and 82 undergraduates), readers who knew little understood more when they followed a coherent order, and readers who knew more understood more when they followed a less coherent one (11 to 21 readers per cell; on inference measures, not on memory for the text). Readers chose their own order, and the overview the experimenters varied had no significant effect. In a 2018 study 80 secondary pupils learned less from a networked hypertext than from a linear text. *[observation; undergraduates and school pupils; H4, H14, H16; sources: Salmeron2005, Salmeron2006, Hypertext2018]*
- **Separate elements first.** Material with many interacting parts was learned better when shown first as separate elements and then joined in two of four small experiments, both with trade students new to the topic (22 and 18). The other two, with apprentices who knew more (25 and 18), showed no difference. With first-year accounting undergraduates the advantage held for the less expert and reversed for the more expert. *[controlled study; other: trade students and apprentices of school age, and undergraduates; H4, H15, H16; sources: PollockThesis2000, Pollock2002, Blayney2010]*
- **Part-task practice.** Practising the parts of a task separately transferred badly when the parts are performed at the same time in the whole task, and not when they are performed in turn; experienced learners gained less or lost more; and practising the whole task with emphasis shifted between its parts worked. This is a meta-analysis of 37 studies of this and one other strategy, read as an abstract only. Whether proving is a task whose parts run at the same time is our own inference. *[controlled study; other: adult trainees; H3, H4; source: Wickens2013]*
- **Whole-task courses.** A meta-analysis of 12 courses built around whole tasks reports d = 0.79, but none of the 12 studies was randomised and three had one group only. *[observation; other: mixed, more than half students in higher education; H3, H4, H16; source: Costa2022]*
- **The one proof study found.** 45 undergraduates who chose their own group, three days, real analysis. The authors present the two arms as analogues of part-task and whole-task teaching, but both worked on whole proof tasks and differed only in whether four supports were introduced one after another or together. Proof skill did not differ overall. In an exploratory split, weaker students gained most when the supports were taught together. *[controlled study; undergraduates; H4, H20; source: Sommerhoff2021]*
- **Comparison.** Studying two cases side by side with a prompt to compare beats studying the same cases in turn: d = 0.37 in the fairest pooled comparison and d = 0.23 in mathematics (nine experiments, in a table its authors flag as confounded). In one laboratory study of 128 undergraduates, 48% of those asked to compare carried the principle to a new case, against 19% of those who read the cases in turn. In school algebra the gain was consistently in flexibility of method, and sometimes in conceptual knowledge for pupils who already knew one method. The pooled studies found no effect of experience. *[controlled study; undergraduates, and school pupils in algebra; H3, H5, H6, H17; sources: Alfieri2011, Gentner2003, WWC2015, Durkin2017]*
- **Learner control.** Giving learners control of their study shows about no average effect (g = 0.05 over 29 effects in one meta-analysis; "no different" in a second, on adult training). Neither abstract reports prior knowledge as a moderator; a handbook chapter says control helps only with high prior knowledge and added support, and calls its own evidence thin. *[controlled study; other: mixed, school and college students and adult trainees; H14, H16, H17, H19; sources: Karich2014, Carolan2014, ScheiterLC]*

**The pattern (our own inference).** In most strands the answer depends on what the learner already knows: text cohesion, order in hypertext, separate elements first, part-task training, and comparing methods in school algebra. It does not in two: the pooled comparison studies found no effect of experience, and the learner-control meta-analyses report none. For knowledgeable learners the measured results are mixed and small. Nothing tests separately written units against connected prose, and nothing is about proofs. *Confidence:* low.

**Studies the search missed.** B's own literature has studies that vary how a proof is presented: linear, structured in levels with the main idea first, or cut into annotated steps. One found that readers of structured proofs did no better than readers of ordinary text. These are the nearest direct tests of H4 and H6, and B's brief now asks for them. *[search snippet only; source: Fuller2011]*

## 3. Fields considered and not added

### 3.1 Candidates that were verified and challenged

Each of these 22 candidates was re-read by one agent and attacked by a second, and then attacked again in the refutation pass. Each verdict says which part of the test it fails: the inclusion test; "missing from the list" (would the letter as worded be led to it?); or our own third test, whether there is enough for a report of its own. Where a letter as worded would pass a topic over, the verdict says so and section 4 amends the letter.

Each entry gives two confidences: in the findings as stated, and in the coverage judgment. "Coverage test" says how the coverage judgment was checked. In stage 2 most checks were blocked by a search limit; the refutation pass then checked 13 of the 14 blocked ones, mostly at snippet level. Findings are given in the form they took after both attacks. Section 5 lists every source for each entry, and section 6 the objections.

##### Candidates whose question goes into A's amended brief (see Q in section 2)

#### 3.1.1 Learning from connected text versus small units read in a chosen order

**Verdict.** Not added as a field. The literature is in A's handbooks, but A as worded would not be led from it to the question of units. That question goes into A's amended brief (section 4). **Coverage test:** partly checked. **Confidence:** medium in the findings; medium that A holds the literature.

**Scope.** Research on how readers learn from explanatory text: how much linking text a reader needs given what they already know, and what happens when text is cut into pieces read in a chosen order.

**Why it is not a new field.** The standard handbooks of field A already carry sections on reading comprehension and a chapter on learner control, and the key 1996 paper is cited across reviews of that kind. The evidence is also too thin for a whole report: school pupils or undergraduates, texts of about a thousand words, one sitting, never proofs. One sentence in A's brief is enough to stop a narrow reading of A from skipping it.

**Decision it could change.** Whether the library needs authored connective text, or long-form routes, beside the four kinds of small unit in H4. The question of a coherent default order for newcomers is largely settled already by H15 and H16.

**Findings.** Given, as corrected, under Q in section 2.

**Set aside.** The screen-versus-paper leg and the structured-authoring leg are rejected as fields, and the optional note for K is dropped. The challenger accepted the dossier's rejection of both without re-testing them.

#### 3.1.2 Instructional design: cutting a complex skill into separately taught pieces

**Verdict.** Not added as a field. The data are in A's cognitive-load and training literature, but A as worded would not be led to rule on H3 and H4. That question goes into A's amended brief (section 4). **Coverage test:** partly checked. **Confidence:** medium in the findings; medium that A holds the literature.

**Scope.** What the instructional-design and training literatures say about teaching a complex skill as whole tasks or as separate parts, when cutting helps or harms, and for whom.

**Why it is not a new field.** Every finding here that has data belongs to cognitive-load or training psychology, which a report on A reaches. What remains is a design question (should the stored unit be the studied unit?), not a field to survey. The sentence is still needed, because an author who starts from memory techniques would miss this literature.

**Decision it could change.** Whether the small unit the library stores is also the unit a learner studies, or whether study is built around whole proofs with units as support. Also whether technique practice apart from proofs comes before, alongside or after whole proofs.

**Findings.** Given, as corrected, under Q in section 2.

**Set aside.** The challenger rejected the claim that error-management training and structured debriefs lack a home: learning from errors is A's territory and debriefs come from work teams with no platform decision attached. It also rejected the claim that reuse of learning objects was never measured (about 20% are reused) and placed that strand in F or K.

#### 3.1.3 Analogical transfer and learning by comparing cases, methods or proofs

**Verdict.** Not added as a field. Transfer is A's and comparison of examples is O's question as worded. The bearing on studying a pair of proofs goes into A's amended brief (section 4). **Coverage test:** not checked; the one candidate whose coverage was never tested by search. **Confidence:** medium in the findings; low that A and O cover it.

**Scope.** Experiments on when learners notice that two things share a structure, and whether comparing them side by side helps more than studying each alone.

**Why it is not a new field.** The topic is already inside the list. Analogical transfer sits in the standard transfer chapter of A's literature, abstracting a shared idea from examples is O's question as worded, and the one proof-level paper in B's literature cites the comparison work. The only real risk is that a memory-centred A report gives it one paragraph, and a sentence in A's brief fixes that.

**Decision it could change.** Whether a connection between two units is something the library displays or something the learner performs. That decides whether an aligned pair with a compare prompt can be a practised object, when a second proof is offered, and what earns credit on a connection (H3, H5, H17).

**Findings.** Given, as corrected, under Q in section 2.

**Set aside.** The variation-theory strand (designing task sequences by what is varied and what is held fixed) is rejected: no finding was verified and the one source opened concerns one school teacher's lessons. The idea of sorting problems by underlying idea as a measure of understanding is also dropped as a finding, since its source was not opened and concerns physics.

#### 3.1.4 Adults who direct their own long study, and learner control of study

**Verdict.** Not added. Learner control is in A's standard handbook (checked), and goes into A's amended brief. The self-direction and serious-leisure half is not a field: it records participation and self-report, never what was understood. Its one usable observation, that adults learning without a course are seldom alone, is carried under R as testimony. **Coverage test:** partly checked. **Confidence:** medium.

**Scope.** Adult-education and leisure research on adults who study for years with no teacher or course, plus a separate question: what happens when the learner, not the system, controls order, pace and amount of practice.

**Why it is not a new field.** The cluster is two fields. Learner control already has its own chapter in a handbook that an author on letter A would start from, so it needs one sentence there and no more. The self-direction half is probably not covered by letter I, but it counts projects, hours and self-reports and never measures what was learned, so it cannot change the approach.

**Decision it could change.** Whether free choice of what to study (H14, H19) is the default everywhere, or widens as the profile shows knowledge of an area, with the computed path (H16) as the default until then. It does not decide when to ship peer-finding (H24).

**Findings.** Given, as corrected, under Q in section 2.

**Set aside.** See the verdict: the self-direction half is not a field, and its one observation is carried under R.

##### Candidates whose sentence goes to field A

#### 3.1.5 Retention of studied knowledge over years and decades of disuse

**Verdict.** Not added. Covered by A as worded: memory over decades is memory. A sentence makes sure A treats it on its own time-scale. **Coverage test:** checked at snippet level in the refutation pass (the lifetime study of school algebra is discussed in mainstream writing on learning). **Confidence:** medium.

**Scope.** What adults keep years to decades after formal study, what predicts it, and whether they can tell what they still know.

**Why it is not a new field.** The literature sits inside A. It is also thin: about a dozen cross-sectional studies, mostly from 1975 to 1995, none on proof-based mathematics. The risk is that A treats retention over decades as a footnote to spacing experiments lasting weeks, which one sentence prevents.

**Decision it could change.** How a returning adult's starting profile (H22) weighs self-report against the entrance examination, and how the profile treats a unit left unused for years.

**Findings that survived both attacks.**

- In 373 former students of one psychology course, memory for names, concepts and relations between concepts fell for roughly the first 36 to 48 months and then held above chance to 125 months. Memory for general facts and for research methods showed no fall over the whole period; the authors note that methods were highly structured, practised more often and applied in coursework. The tests were recognition and cued recall, and the sample was partly self-selected and cross-sectional. *[observation; other: adult former students of one distance-learning psychology course; bears on H4, H22, H23; sources: Conway1991, Bahrick1984]*
- How much survives depends on the depth of original learning. School Spanish retention over 50 years was predictable from the level of training and grades, and a review found more original learning means more retained, with no evidence that ability changes the rate of loss. In the psychology course, the course grade explained only 5.5% of retention variance (4.1% entered last). The authors put the gap from the Spanish study down to having one course where it had several levels; they say the grade was a sound measure and that for a single course the relation is small. *[observation; other: adults tested years to decades after school or university courses; bears on H17, H22, H23; sources: Bahrick1984, SembEllis1994, Conway1991]*
- Mean confidence fell with time faster than performance did, to the guessing level on some tests while performance stayed above chance: former students under-estimated what they kept. Within the sample, higher confidence still went with better performance (up to 20.7% of variance on one test). One study, on multiple-choice and cued-recall items. *[observation; other: adult former students of one distance-learning psychology course; bears on H22; sources: Conway1991]*
- In the one lifetime study of school mathematics, later courses that used school algebra, not grades in the algebra course, went with its survival over decades. It is cross-sectional, those who continue in mathematics differ from those who stop, and nobody on this project opened the paper. *[observation; other: about 1,700 US adults tested up to 50 years after school algebra; bears on H17, H23; sources: BahrickHall1991]*

**Set aside.** The ageing half (how speed, working memory and knowledge change with age) and the dossier's sentence for letter P are dropped. The topic is reachable from A and P, and no platform decision is left that it would change beyond ordinary practice under G.

##### Candidates whose sentence goes to field B

#### 3.1.6 Second-language acquisition, and the language of proof

**Verdict.** Split. **Second-language acquisition itself: rejected.** The three leads examined (extensive reading, the share of words a reader must know, the four strands of a course) did not hold up for this audience on re-reading. **The language of proof: covered by B,** whose literature holds the studies of proof-writing conventions. **Coverage test:** partly checked. **Confidence:** medium.

**Scope.** What applied linguistics has found about adults becoming fluent readers and writers of a language, read as an analogy for fluency in the language of mathematics, plus a smaller literature on the language of proof.

**Why it is not a new field.** Analogy alone is not the ground: J and N are on the list by analogy. The ground is that each lead weakened when its source was re-read: the 98 per cent rule rests on a regression over four points, the extensive-reading effect shrinks to 0.37 with equivalent groups, and the four strands have no test. What does bear on proof, its written conventions, B already studies.

**Decision it could change.** Whether the knowledge profile holds a separate reading state and writing state for each unit (H22, H20), and whether the conventions of proof writing are taught units beyond the four kinds in H4.

**Findings that survived both attacks.**

- Mathematicians hold that proof writing follows the conventions of academic language. Undergraduates were often unaware of those conventions or of how objects are introduced in a proof. A small study of comments on graded proofs already analyses them with second-language feedback categories. Both are known at abstract or summary level only; sample sizes for the first were not seen. *[observation; undergraduates; bears on H1, H4, H20; sources: LewMejiaRamos2019, Moore2018]*
- The well-known rule that a reader must know 98 percent of the words rests on 66 students and a figure taken from a regression, not a tested condition; the original paper was not opened. A 2023 replication with 104 adult learners partly supported a roughly linear relation but not the threshold: at 98 percent most readers missed the 85 percent accuracy mark. Accuracy with every word known was 0.23 to 0.76; that this makes share of terms known a poor measure is our own inference. *[controlled study; other: adult and near-adult second-language readers of English; bears on H15; sources: Kremmel2023, Schmitt2011, HuNation2000]*
- Extensive easy reading has a small positive effect in language classes: 0.37 in the 15 datasets with equivalent groups at pretest, against 0.55 overall. A 2025 meta-analysis (abstract only) found larger effects when learners' choice of text was limited and accountability was imposed. This is a fact about teacher-run classes of a semester to a year, measured by reading tests. *[controlled study; other: classroom learners of English as a second or foreign language, children to university students; bears on H17, H19; sources: Hamada2020, ERMeta2025]*

**Set aside.** Extensive reading, lexical coverage and the four strands are rejected as leads: a small classroom effect that grows when choice is restricted, a threshold replications did not support, and a framework with no test. The controlled-language items aimed at M or E are not passed on because nobody opened them.

#### 3.1.7 Being stuck on a proof, and setting a problem aside to return later

**Verdict.** Not added. Covered three ways: the experiments are A's, a study of mathematicians recovering from proving impasses sits in B's core journal, and mathematicians' testimony on setting a problem aside is C's. A sentence goes to B, with a pointer to C. **Coverage test:** checked at snippet level in the refutation pass. **Confidence:** medium in the findings; low to medium in the coverage.

**Scope.** Research on what people do when stuck on a problem, and on whether leaving it and coming back helps (called incubation); the scouts' added topics of daily limits on hard work and of sleep are not carried forward.

**Why it is not a new field.** The evidence is too thin for a report of its own: one meta-analysis of puzzles lasting minutes, one self-report diary study, a two-study null on a mathematics puzzle, and two sources on mathematicians that nobody could read. Its conclusion about proofs would be our own inference.

**Decision it could change.** What the desk offers when a learner is stuck on a proof: a hint, a prompt towards a specific productive action, or setting the problem aside. It bears on H18 and H20.

**Findings that survived both attacks.**

- A meta-analysis of 117 experimental comparisons (3,606 participants, median 25 each) found that setting a problem aside and returning to it improved solving, with a weighted mean effect of 0.29 (95% interval 0.21 to 0.39); 85 of 117 effects were positive. The effects vary about as much as they average. Longer preparation went with a larger effect, and one included study on an insight mathematics puzzle with 20 minutes of preparation found an effect (seen only as a row in the meta-analysis's table). *[controlled study; other: laboratory participants on word, insight and divergent-thinking puzzles; bears on H18, H20; sources: SioOrmerod2009]*
- No controlled study of setting a proof aside for hours or days was found. The largest test on a mathematical task is two randomised studies of undergraduates on a mathematics puzzle (231 and 252 people), which found no gain from a 2.5-minute break after 3 minutes of work. It is an unpublished dissertation, known from its abstract. *[controlled study; undergraduates; bears on H18, H20; sources: Shaw2020]*
- In two diary studies of physicists and writers (98 and 87 people), about 20% of each day's self-chosen most creative idea came during mind wandering and about 80% came while working. Ideas that broke an impasse came during mind wandering more often (26.2% and 19.7%) than other ideas (13.9% and 9.2%). This is self-report with no record of how time was split, and the authors say the causal role is not established. *[observation; other: professional theoretical physicists and professional writers; bears on H19; sources: Gable2019]*

**Set aside.** The second proposed sentence, for letter I on daily limits and fatigue, is dropped: the four-hour claim rests on two old textbooks in a paper that any report on I or J will open, and the rest is null results. Sleep and rest after learning stay with A, with no change to its brief.

#### 3.1.8 Didactic transposition and praxeologies: what rewriting does to mathematics

**Verdict.** Not added. Covered by B as worded: the tradition is a recognised strand of university mathematics education research. A sentence secures the two questions B might pass over. **Coverage test:** checked at snippet level in the refutation pass (an encyclopaedia entry, a 2024 article and a 2024 handbook chapter on it in university mathematics). **Confidence:** medium.

**Scope.** How scholarly mathematics is selected and rewritten for study, and a model of knowledge as task type, technique, justification and theory.

**Why it is not a new field.** The tradition publishes in B's own journals, and the one standard tertiary survey that was opened names it four times, so a B report would meet it. Its literature on content selection is small by its authors' own account, and nothing in it measures learning. What a B report would probably miss is the two specific questions, and one sentence in B's brief secures those.

**Decision it could change.** Whether "type of task" becomes a kind of unit and each technique carries a stated scope (H4). Whether every unit must record the question it answers, and whether programmes and textbooks are treated as earlier selections and not neutral sources (H7, H11).

**Findings that survived both attacks.**

- Chevallard models knowledge as four parts: a type of task, a technique, a discourse that justifies the technique, and a theory. Every technique has a scope smaller than its task type. This is a way of describing content, illustrated on school arithmetic; no learners were studied and nothing shows it improves understanding. *[expert testimony; other: theoretical model illustrated on school arithmetic; no learners studied; bears on H4; sources: Chevallard2019]*
- Bosch and Winslow say one can interpret almost all university mathematics education research as taking the content to be taught as more or less given. They call earlier studies of how content is selected "not very numerous", and conjecture that calculus textbooks probably draw more on earlier textbooks than on scholarly sources. This is two authors' framing, not a systematic review or a measured result. *[expert testimony; other: researchers' reading of the university mathematics education literature; bears on H11; sources: BoschWinslow2020]*
- The ICME-13 survey of tertiary mathematics education (2016) names this theory four times as the frame of single studies. It never mentions transposition or reasons for being, and uses the word praxeology once. This is one survey, read in part. *[our own inference; other: one survey of the research literature; bears on H11; sources: ICME13Tertiary]*

**Set aside.** The proposed sentences for O and P (Davydov, Krutetskii, Galperin) are rejected: nobody read any of those sources and all concern schoolchildren. The United States programme history goes to the history candidate, and the claimed bearing on H13, H14 and H18 is dropped.

#### 3.1.9 How much experts leave out when they describe their own methods

**Verdict.** Not shown to be covered, and not added. **The training literature is rejected** on distance of evidence: every trial concerns trainees learning job procedures, mostly surgical. **The part that concerns mathematicians,** observation of their work set against what they say they do, sits in B's literature (an eye-movement study of research mathematicians reading proofs, in B's flagship journal). So the sentence goes to B, with a pointer to C, and one item goes to the list of things only a prototype can settle. **Coverage test:** checked at snippet level in the refutation pass. **Confidence:** low to medium.

**Scope.** Studies of how complete experts' own accounts of their work are, the structured interviews (called cognitive task analysis) that recover more, and whether teaching built from such interviews works better.

**Why it is not a new field.** C as worded collects mathematicians' own accounts and would not reach the training literature, so in the ticket's sense the topic is missing. It is not added because no training trial concerns mathematicians or proof, the literature is small, and how much mathematicians leave out can only be learned by trying an elicitation, not by more reading.

**Decision it could change.** Whether written sources alone (H11) are enough to write technique units and units on making definitions (H3, H7), or whether making the library needs a step that draws the missing decisions out of mathematicians.

**Findings that survived both attacks.**

- Experts' unprompted accounts of a procedure are incomplete, and prompting recovers more. In one study, three surgeons each described 44% of a task list unprompted and 66% when prompted. This is an illustration only: three people, a physical procedure, scored against a list the interview method itself produced. No percentage carries over to mathematics. *[observation; other: three expert surgeons, one procedure; bears on H3, H7, H11; sources: Sullivan2014]*
- Training built from such interviews beat training built other ways in a meta-analysis of 20 studies (56 comparisons): unweighted mean effect 0.871 in standard-deviation units (SD 0.846), over cases that are not independent. All are procedural training. *[controlled study; other: military, medical, industrial and government trainees, and some university students; bears on H3, H8, H11; sources: TofelGrehl2013, Edwards2021]*
- The study nearest the audience: an undergraduate biology laboratory course (n = 314, double-blind) compared interview-derived instruction with an award-winning instructor's own. Effects on written lab reports were small, 0.23 to 0.31 in standard-deviation units. How students were assigned was not seen, and the source of the content is mixed up with who wrote and delivered it. *[controlled study; undergraduates; bears on H3, H7, H11; sources: Feldon2010bio, TofelGrehl2013]*

**Set aside.** The case for a whole report was rejected because nothing studied is close to proof-based mathematics. The '70% of decisions omitted' planning number was rejected because it traces only to an unread 2009 book chapter. The dossier's long brief sentence, with its interview protocol, was replaced by a shorter one.

##### Candidates whose sentence goes to field C

#### 3.1.10 History of mathematics as a guide to teaching order and selection

**Verdict.** Not added. C as worded names teaching traditions, and the genetic and original-source traditions are among them; this is the scouts' assignment and was not checked against C's literature. No university-level outcome study was found, so there is too little for a report. **Coverage test:** partly checked at snippet level in the refutation pass (undergraduate primary-source projects publish in B's outlets, with no outcome data returned). **Confidence:** low to medium.

**Scope.** What the genetic method, guided reinvention and study from original sources say about how a topic should be introduced, and what outcome evidence exists.

**Why it is not a new field.** By the entry's own account it would change only small decisions about what a unit carries. What is left with findings is thin: testimony, one weak school-level comparison, and no university-level outcome result.

**Decision it could change.** Small decisions about what a unit carries: whether a definition unit shows the problem that forced it and its rival forms (H7), whether an original proof sits among a theorem's proofs (H5), and which theorems to recommend for self-discovery (H18).

**Findings that survived both attacks.**

- The one comparison we read is a weak quasi-experiment. 260 German ninth-graders in ten intact classes were allocated as whole classes, seven against three, by no stated rule. The author says the groups did not differ beforehand and that the source-reading classes did significantly better on both tests, but prints no test statistics; prior marks were 3.16 and 3.29. *[observation; school pupils; bears on H5, H17; sources: Glaubitz2011]*
- All ten classes had the same conventional introduction first. The study therefore tests source reading after a unit is learned and says nothing about introducing a topic through its genesis. The gain in attitude was largely limited to pupils already interested in mathematics. *[observation; school pupils; bears on H5, H7, H18; sources: Glaubitz2011]*
- Nothing we read shows that teaching with history improves understanding, which is not the same as showing it does not. A 2007 review found 7 of 78 papers in two 2004 conference proceedings were empirical, not all on effectiveness; of the five effectiveness studies it names, the one at college level is a study of attitudes. *[observation; other: mixed, mostly school pupils and trainee teachers; bears on H5, H7, H18; sources: Jankvist2007, Glaubitz2011]*

**Set aside.** The half on how the university canon was assembled is rejected. Nobody could open the curriculum histories, the one source read (on Bourbaki) concerns research mathematics and not curricula, and the decision it was meant to change is not in H11.

#### 3.1.11 Theory met as problem sheets and defended in one-to-one conversation

**Verdict.** Not added as a field: it is one system, not a field. C names teaching traditions, but this one is described almost only in Russian, so a C report would probably not reach it; C's brief is amended. Judging by follow-up questions goes to G, and a full teardown of the course belongs to the second wave under F. **Coverage test:** checked at snippet level in the refutation pass (no English account was returned). **Confidence:** medium in the findings; low in the coverage.

**Scope.** The Russian problem-sheet tradition ("listki"), in which a learner solves a sequence of problems alone and defends each solution to a teacher; and, separately, judging understanding by follow-up questions.

**Why it is not a new field.** The evidence is three Russian practitioner texts with no comparison group. That is enough to name a design and its stated costs, not to fill a report.

**Decision it could change.** Whether a learner meets a theorem by default as a ladder of problems or only by choice, and whether the next step opens only when the whole previous required set is closed (H18, H4, H15). Also whether a truthful profile (H22) can be drawn from finished written work or needs follow-up questioning, which collides with the proposal that an ordinary sitting needs no live AI. This evidence can inform both decisions but cannot settle either.

**Findings that survived both attacks.**

- In the Moscow school 57 analysis course, the pupil solves each problem alone, writes it up and tells it to a teacher, who asks extra questions. Acceptance is logged with a plus and no marks are given, over more than fifty sheets in three or four years. The next required sheet opens only when the previous one is closed, optional sheets are free, and the class is kept in step. Test papers were also set, so the conversation was not the only check. There is no comparison group and the pupils were highly selected. *[expert testimony; other: highly selected school pupils aged about 13 to 17, one Moscow school; bears on H4, H13, H14, H15, H17, H18, H22; sources: Davidovich2008]*
- The school 57 teachers say the sheets are "only the outer frame" and the substance is the one-to-one talk, which supplies other solutions, links to earlier sheets and the gaps between problems; if it turns into a test, only the appearance of teaching remains. A second memoir confirms that no written solution was accepted without detailed questioning. But the system's critics call it self-teaching "under a teacher's guidance", effective, they say, for strong pupils who can work alone, and they name a correspondence school that used sheets with a written preface at a distance. *[expert testimony; other: selected school pupils in Russian mathematical schools and circles; bears on H5, H17, H18, H20, H22; sources: Davidovich2008, KovaldjiKanelBelov2015, Neretin2021]*
- Practitioners state these costs: monotony, pupils who cannot read mathematics alone or work in a group, an "eternal debt" of unsolved problems felt as a heavy load, and unpaid, labour-heavy teaching. Critics add that pupils see few alternative solutions and that a sheet on one topic is itself a hint. How much theory was covered is contested: one memoirist says almost nothing in two to three years, by design, and credits it with a gain in exact reasoning and initiative. *[expert testimony; other: selected school pupils in Russian mathematical schools and circles; bears on H1, H13, H17, H18, H19; sources: Davidovich2008, KovaldjiKanelBelov2015, Neretin2021]*

**Set aside.** Posa's problem threads and the French oral forms (weekly board orals, the agregation lesson) are left out of the brief sentences: the challenger did not test them, Posa's method treats advanced material as a by-product, and the French items were never checked. The claim of high confidence is also rejected.

##### Candidates whose sentence goes to field D

#### 3.1.12 How mathematical results are certified and passed on between people

**Verdict.** Not added as a field. D's wording does not name certification, so a D report might pass over it, but the earlier studies sit in philosophy of mathematical practice and mathematics education, which are D's literature. D's brief is amended. D reports the evidence; K (3.1.22) owns the ruling on what a reviewed state may claim. **Coverage test:** checked by search in the refutation pass (snippets). **Confidence:** medium.

**Scope.** Studies of what referees and readers of proofs actually check and how a result comes to be trusted; two weaker strands (unwritten expert knowledge, learning with other people) did not survive.

**Why it is not a new field.** The main refereeing study says the few earlier studies come mainly from philosophy of mathematics and mathematics education, and its reference list bears this out. So the material sits in the literature of D, B and G; the gap is in D's wording, not in what D would find. It is also one question backed by a handful of small studies, too little to fill a report.

**Decision it could change.** What a "reviewed by a human" state may claim for units that cannot be machine-checked, and whether machine checking should come before human review (H10, H11).

**Findings that survived both attacks.**

- Refereeing of research mathematics is usually not line by line. There is often only one referee; referees concentrate on key or suspicious places, weigh the author's track record, and rarely find outright mistakes. Effort varies widely and some reports do certify a full check. The evidence is 95 interviews (87 with editors, mostly of high-ranking journals) and referee reports, not observed refereeing. *[observation; mathematicians; bears on H10, H11; sources: Greiffenhagen2024]*
- 109 research-active mathematicians disagreed substantially on whether a purported proof in undergraduate calculus was valid; applied mathematicians accepted it more often than pure mathematicians. The study measures agreement on validity, not how well reviewers catch errors. Only the abstract was seen. *[observation; mathematicians; bears on H10; sources: Inglis2013]*
- A computer scientist (Lamport) classified the 84 Mathematical Reviews written by one careful ring theorist (Bergman): 28 report an error in a proof or result and 11 a wrong result. The classification is one unblinded rater's and depends on what he judged the author to have believed; in the first 51 he resolved one borderline case so as to match his earlier count. They are not a rate. *[observation; mathematicians; bears on H11, H10; sources: Lamport2019]*

**Set aside.** Two strands were rejected. Unwritten expert knowledge: no study of mathematicians was opened by anyone. Learning with others: the evidence is on enrolled undergraduates in taught courses and bears mainly on H24, which is deferred.

##### Candidates whose sentence goes to field E

#### 3.1.13 Network science of mathematical knowledge: computing importance or prerequisites from a graph

**Verdict.** Not added. Covered by E as worded: E names proof-assistant libraries, and the core paper cites earlier network studies of the Isabelle and Mizar libraries. A sentence adds the validation question. **Coverage test:** checked in the refutation pass from the papers' own related work. **Confidence:** medium.

**Scope.** Network analyses of formal libraries and mathematical reference works, and any test of a computed ranking or edge set against human judgement.

**Why it is not a new field.** The one strong source is a network study of a proof-assistant library, which is E's own wording, and it names earlier E work as its predecessors. The central question has almost no literature, so a separate report would restate one paper and report an absence. What E might skip unprompted is the validation question, and one sentence supplies it.

**Decision it could change.** H11: whether importance can be computed from a network at all, from which graph and measure, and what human reference it is checked against before a learner sees it. H10/H15: whether Lean dependencies can stand in for prerequisites or must be authored at human level.

**Findings that survived both attacks.**

- In Mathlib's full compiler graph, raw in-degree is led by Lean plumbing (OfNat.ofNat 89,936; Eq.refl 69,580), and by the authors' one-line example the Chinese Remainder Theorem is outside the top 100. The same paper judges that in-degree among inductive types does track importance (Category, Real, Module), and offers the hand-written subgraph as a closer proxy for human-intended dependencies. It compares no measure with a human list. One unreviewed preprint on one commit. *[observation; other: a formal mathematics library (no human participants); bears on H11, H10; sources: Li2026]*
- In the same library 74.2% of dependency edges are inserted by the elaborator (the part of Lean that fills in what the author left implicit) and are not in the source. Edges split 8.1% statement-only, 43.9% proof-only and 48.0% both, so at most the proof-only share could change with the proof chosen. Connections such as motivation or analogy are not recorded at all. *[observation; other: a formal mathematics library (no human participants); bears on H10, H15, H17, H5; sources: Li2026]*
- PageRank on HOL Light and Flyspeck proof graphs did worse than direct lemma-quality measures at picking lemmas useful to automated provers (41.4% against 46.2% of problems solved). The test is usefulness to machines, not human judgement. *[observation; other: a formal mathematics library (no human participants); bears on H11; sources: KaliszykUrban2014]*

**Set aside.** Bibliometrics of papers is rejected: papers and citations are not theorems. One 2025 preprint does rank 1.88 million theorems by citation, and it too has not been checked against expert judgement; it goes to E with the sentence. The route-shape decision for H16 and H17 rests on one small experiment with image sequences and fails the inclusion test.

#### 3.1.14 Programs that make definitions and conjectures and score their interest

**Verdict.** Not added. Covered by E: the standard position paper on formal mathematical reasoning has a section on conjecturing and on computing interest, and a 2025 paper it leads to summarises AM, Graffiti and HR in its related work. The inclusion test is passed only weakly, since no hypothesis proposes ranking definitions or conjectures by computed interest. **Coverage test:** checked in the refutation pass by opening those papers. **Confidence:** medium.

**Scope.** Fifty years of programs that generate concepts and conjectures (AM, Graffiti, HR and recent learned systems): the moves they use, how they decide what to keep, and whether those criteria match what mathematicians single out.

**Why it is not a new field.** An E report would reach this line within one citation. Only one small decision is left once the parts owned by K, B, D and the design question on exercises are removed: whether any computed criterion of worth can be trusted when the library ranks definitions and conjectures.

**Decision it could change.** Whether the library can trust any computed criterion of worth when it selects or ranks definitions and conjectures (H11). It also bears, weakly, on whether a "way of making a definition" can be a typed unit with a stated list of moves (H7).

**Findings that survived both attacks.**

- The HR program builds concepts with 8 fixed rules. On 20 group-theory definitions that its own authors chose from a textbook, it re-invented 9, all elementary, and missed every subgroup notion (normal subgroup, quotient, coset, index, simple group). The search ran over groups up to order 6, and the authors do not claim the rules cover all interesting concepts. *[observation; other: one discovery program working on small finite groups (no human subjects); bears on H7, H4; sources: Colton1999]*
- A collaborator of Graffiti's author reports that its conjectures inspired about eighty papers and parts of five PhD theses; the figure rests on her own bibliography. Conjectures 1 to 746 came from the 1980s version, before the well-known informativeness rule (the Dalmatian heuristic) existed, and the author chose by hand which to announce. The record belongs to the program across versions plus its author's selection, not to one rule. *[observation; mathematicians; bears on H7, H8, H18; sources: DeLaVina_history]*
- In one 2025 system, simple stated measures of interest mostly do no better than random at rediscovering textbook items in 60-second runs (random 4.68, novelty 4.50, parsimony 4.94 on one starting theory); one stated measure, comprehensibility, scored about twice random (8.23) because it rewards simple items. The best learned measure averaged about 24 of 180 items on one starting theory, with wide spread, and was tuned and scored on the same list. *[observation; other: one software system scored against textbook lists (no human raters); bears on H11, H8; sources: Tsoukalas2025]*

**Set aside.** The verdict to add a new field was rejected: the work is reachable from E's own literature within one citation. Reverse mathematics, experimental mathematics as a way of learning, and proof shortening were already set aside by the dossier as belonging elsewhere or unverified.

##### Candidates whose sentence goes to field G

#### 3.1.15 How accurately learners judge their own understanding, and what self-report is worth

**Verdict.** Not added. The literature is A's (judgments of one's own learning are core material of learning and memory) and B's (the nearest proof studies); the decision sits with G, whose brief gets the sentence. **Coverage test:** partly checked. **Confidence:** medium.

**Scope.** Experiments on how well people's own ratings of their understanding match tested understanding, what improves the match, and how far a platform may rely on such ratings.

**Why it is not a new field.** The findings are real and bear on live hypotheses, but existing letters already hold the literature. Accuracy of self-judged comprehension has its own chapters in A's standard handbook, learner-declared confidence and honest-reporting scoring rules sit in G's literature, and B holds the nearest proof studies. What no letter would do unprompted is tie this evidence to H15 and to the self-report clause of H22, and one sentence in G's brief does that.

**Decision it could change.** Who judges "statement fully intelligible" in the unlock rule (H15): the learner, or only a produced explanation or a test. Also how much weight the entry self-report and uploads carry in the profile (H22, H21), and how much control over study rests on the learner's own monitoring (H14, H17, H19).

**Findings that survived both attacks.**

- Without help, readers are poor at telling which texts they understood better. In a meta-analysis of 115 mostly laboratory studies, the mean within-person correlation between judged and tested comprehension in the 243 effects without any intervention was 0.178, or about 0.31 after the authors' correction for unreliable measurement, which they still call poor. This is relative accuracy (ranking texts against each other), mostly against multiple-choice tests; it says nothing about absolute judgments of one unit, or about proofs. *[observation; other: laboratory readers of short texts, mostly young adults; no mathematics; bears on H15, H22, H21; sources: Yang2022]*
- Judging after producing something beats judging straight after reading. In the same meta-analysis a summary written after all the reading raised accuracy by 0.210 and keywords by 0.184; the immediate versions did nothing. "Delayed" means minutes later in the same session, and the gain is from about 54.5% to roughly 60% correct discrimination (the second figure is the challenger's own interpolation). The authors warn that learners may not volunteer the effort. *[controlled study; other: laboratory readers of short texts, mostly young adults; no mathematics; bears on H15, H17, H22; sources: Yang2022]*
- People rate their understanding of how things work lower after trying to explain it, and knowledge of procedures appears exempt. Preregistered work in 2023 confirms the direction but finds part of the fall with no explanation at all, and a fall after explaining something else, so the large effect sizes of the original uncontrolled design should not be quoted. The step from devices to proofs is inference. *[controlled study; undergraduates (original study); other: online adults (2023 experiments); bears on H1, H15, H22; sources: RozenblitKeil2002, JDM2023]*

**Set aside.** The confidence-elicitation strand (certainty-based marking, scoring rules, over-claiming foils) is rejected as grounds for a decision. No current hypothesis asks for learner-stated confidence, a scoring rule needs a score the fixed aim bars, and its sources were seen only as search-result text.

#### 3.1.16 Validity theory: what a learner profile is entitled to claim

**Verdict.** Not added. Covered by G as worded: validity is the central question of measurement, and the standard review of learner modelling (Pelanek 2017, read in part) states the grain trade-off, identifiability and validity against predictive fit. A sentence makes G argue H22 instead of assuming it. **Coverage test:** checked by search. **Confidence:** medium.

**Scope.** What argument must stand behind a profile claim, and whether the claim is a number, an ordered level or a dated record.

**Why it is not a new field.** What is left beyond G's own literature is a requirement on how G argues for H22, plus one disputed philosophical objection, which one sentence secures.

**Decision it could change.** What kind of statement the profile makes about a unit (a number, an ordered level, or a dated record of unaided work, with "no evidence" as a state), and what written argument must stand behind each claim.

**Findings that survived both attacks.**

- Measurement theory holds two rival accounts of validity. In one (Kane) validity belongs to an interpretation of scores and is argued through four inferences: scoring, generalisation, extrapolation, implications. In the other (Borsboom) a test is valid only if the attribute exists and causes variation in the scores. Known here from secondary accounts only; neither originating paper was opened. *[expert testimony; other: measurement theorists; bears on H22, H23; sources: Hathcoat2013, CookEtAl2015, Kane2013, Borsboom2004]*
- In one sample of 143 first- and second-year undergraduates, a proof-comprehension test validated elsewhere had alpha .53, and comparative-judgement scores of 40-word proof summaries correlated modestly with a 7-item subset of it (r = .28; subset alpha .61) and with course scores (r = .23). The test itself correlated r = .55 with course scores, and the authors call the result acceptable criterion validity. One study; it does not generalise to the platform's audience. *[observation; undergraduates; bears on H20, H22; sources: Davies2020, MejiaRamos2017]*
- In operational tests and simulated data, subscores added value over the total score only under strict standards of reliability and of distinctness from other subscores; a weighted average of subscore and total did so more often. Abstract only. Applying this to a per-unit profile is an analogy: these were fixed tests in one sitting, and the platform has no total score. *[observation; other: examinees in large testing programmes, plus simulated data; bears on H17, H22; sources: Sinharay2010]*

**Set aside.** The group-to-individual finding (variance two to four times larger within individuals) is dropped: it is contested in published letters, its data are mood and physiology, and the claim that nobody had applied it to learning was wrong. The extra sentences proposed for I (showing learners their own measurements) and P are also dropped as thin or reachable without prompting.

#### 3.1.17 Task sampling: how many varied observations a claim needs (generalizability theory, with health-professions assessment as an instance)

**Verdict.** Not added. Covered by G: generalizability theory and task sampling are G's own measurement literature, with mathematics content. What is specific to medicine is design patterns with thin outcome evidence. **Coverage test:** partly checked. **Confidence:** medium.

**Scope.** What medical education has learned about keeping a truthful picture of one person's knowledge of a very large domain over years.

**Why it is not a new field.** The one strand with solid findings, that a single task says little about the next, is already in G's own measurement literature, with mathematics content. Self-assessment and retention are in A's literature without any medical source. What is left that is specific to medicine is a set of design patterns with thin outcome evidence, which fits in one sentence.

**Decision it could change.** How many varied observations, across tasks and occasions, the profile needs before it claims anything about an area, and separately about one unit or connection (H17, H22).

**Findings that survived both attacks.**

- In a study of 105 sixth-grade pupils on 7 hands-on measurement tasks, 49% of score variation came from pupils doing well on one task and badly on another. One task gave a reliability of 0.21 and about 15 tasks were needed for 0.80. Both this study and the next generalise to a broad domain; how much performance varies from task to task within one unit was not measured, and may be much smaller. The figure of 15 must not be carried over to adults writing proofs. *[observation; school pupils; bears on H17, H22; sources: Shavelson1993]*
- In three national medical examinations (n = 6,342), about 80% of error variance lay between items within a case, not between cases. About 35 cases still gave reliability of only 0.54 to 0.58. This is confirmed in the abstract only. *[observation; other: candidates in national medical examinations; bears on H17, H22; sources: Norman2006]*
- The Dutch progress test gives the same end-of-programme test design four times a year from the first year, and each student sees a curve over time. It survives as a described pattern only. Its reliability of 0.92 is for the 200-item total and says nothing about per-unit scores; a 30-item single-subject test gave 0.65 to 0.80. Its 'don't know' option is contested (a crossover study of 298 students found higher reliability without it), and its outcome evidence is one uncontrolled before-and-after at one school. *[observation; other: medical and dental students; bears on H13, H22, H23; sources: Tio2016, Kollster2026, CecilioFernandes2017, Norman2010]*

**Set aside.** Rejected as findings: knowledge 'encapsulation' (a contested theory of diagnosis seen only in an abstract, with no mathematics analogue), the claim that later use is what keeps knowledge (it rests on a study nobody opened), and programmatic assessment as support for an unlock-gate design (mostly perception studies). The 'randomised' label on two small diagnosis experiments was also dropped.

#### 3.1.18 Direct measurement of the connections a learner holds between ideas

**Verdict.** Not added as a field. It is a section of G that a G report built around learner models could miss: a search in the refutation pass found that general surveys of knowledge tracing treat expert-defined prerequisite maps, not links drawn out from a learner. A sentence secures it. **Coverage test:** one search, snippets only. **Confidence:** medium in the findings; low to medium in the coverage.

**Scope.** Methods that draw out and score the links a learner sees between ideas (concept maps, relatedness ratings scaled into networks, sorting by underlying idea) against a reference structure.

**Why it is not a new field.** This is a section of "measuring understanding", not a field. The challenger opened a standard concept-map assessment report (Ruiz-Primo, Schultz and Shavelson 1997, read in part) and found it cites the founding papers of this method on its first page. Two surveys of learner models never mention links drawn out from a learner, so a G report built around learner models could miss the topic, and one sentence in the brief removes that risk.

**Decision it could change.** Whether H17's record of progress on connections can rest on direct link-level evidence, or must fall back to records kept per unit. It also bears on whose structure a learner's connections are scored against.

**Findings that survived both attacks.**

- Rating every pair of n concepts needs n(n-1)/2 ratings: 12 concepts need 66. This cannot be done across a library of thousands of units, and the same paper says larger concept sets give more valid inferences, so validity and feasibility pull apart. In the best-studied method (Pathfinder scaling) a link exists only relative to all the other ratings in the set. *[expert testimony; undergraduates; bears on H17, H22; sources: Trumpower2010]*
- In a laboratory study, 35 psychology undergraduates studied a toy programming language for about 15 minutes and rated 66 concept pairs. Those who held a set of two or three links fixed in advance (8 and 12 learners) scored higher on the problems said to need them (p = .032 and .035, uncorrected). The claim that they did no better on other problems does not survive: no difference test was reported, the problem types overlap, and by the challenger's own count one comparison scale had two items. *[observation; undergraduates; bears on H17, H22, H23; sources: Trumpower2010]*
- In one university mathematics course with 219 students, performance on concept-mapping tasks explained a statistically significant share of final-examination variance beyond other coursework. Only the abstract was read. No effect size was seen, and the course content is unknown, so nothing shows it was proof-based. Any extra assessed task could add such variance without measuring connections. *[observation; undergraduates; bears on H1, H17, H22; sources: EvansJeong2023]*

**Set aside.** The clause on using later learning as a measure of earlier understanding is dropped: it is a proposal with no test, and learner models with prerequisite structure and the transfer literature under A already hold it. A null transfer result from 19 learners is also dropped, because its authors, year and venue could not be established.

##### Candidates whose sentence goes to the design question on exercises

#### 3.1.19 Perceptual learning: classification and matching trials that train seeing mathematical structure

**Verdict.** Not added. Its one decision, whether exercises that need no judging include classification and matching trials, belongs to the design question on exercises, so the sentence goes there with a copy to G. Whether A's standard reviews treat perceptual learning was not confirmed; the method's developers say instruction research has largely ignored it (snippet only). **Coverage test:** one search, snippets only. **Confidence:** medium in the findings; low in the coverage.

**Scope.** Short machine-scored classification, matching and sorting trials with feedback, used as practice or as a measure, plus a smaller strand on how the layout of notation steers reading.

**Why it is not a new field.** The evidence is too thin for a report of its own: a few studies, mostly by the method's developers, none at proof level, and the decision it raises is already the subject of a commissioned design question.

**Decision it could change.** Whether the platform has a second kind of exercise beside "prove or solve": many short machine-scored trials on which form is equivalent, which step is legal or which technique is in use. Also whether response time may enter a mastery rule at all.

**Findings that survived both attacks.**

- In one school study, 68 pupils in grades 9 and 10 did two sessions of 60 matching trials on linear functions, or a paper packet of 32 problems with an answer key. Time on task was comparable, and the control group practised the tested task itself, yet the matching group gained more on writing equations and drawing graphs (F(1,66) = 21.17, no p-value or effect size printed). The trained group also had a computer and feedback after every answer, and allocation is not described. The same paper reports gains held at two weeks and four months for two other modules with school pupils (designs not checked). *[controlled study; school pupils; bears on H1, H3; sources: Kellman2010]*
- 51 psychology undergraduates were randomly assigned to an algebra module (median about 21 minutes) or to no training. The overall effect was marginal (p = .052) and the outcome was judging whether two briefly shown equations were the same, not mathematics. The weaker half beat controls (11 against 15, p = .011). The abler half (14 against 11) did not reliably beat controls, but they trained for only 17.8 minutes on school-level material and no test compared the two halves, so this is not a shown null. *[controlled study; undergraduates; bears on H1, H12, H22; sources: Bufford2014]*
- Known from the abstract only: two experiments with 158 chemistry undergraduates in all. Students with low prior knowledge did best with both sense-making and perceptual-fluency support. Students with high prior knowledge did best with fluency support alone. Random assignment, the outcome measures and any delay are not confirmed. *[controlled study; undergraduates; bears on H1, H16; sources: Rau2015]*

**Set aside.** Rejected: the claim resting on Rau 2018, which nobody could open, and the statement that proficient adults gain nothing. The dossier's claim that no study measures recognition at this level was also cut back, because problem-sorting tasks have been used as a measure in university problem-solving research.

#### 3.1.20 Computing-education research on learning against an automatic checker

**Verdict.** Not added. It is a venue gap, not a missing field: discrete-mathematics proof courses fall under B, and the machine-marked exercise forms are the subject of the design question on exercises. The sentence goes there, with the checker-policy half to the design question on judging proofs and a copy to G. **Coverage test:** one documentation page searched in the refutation pass; weakly tested. **Confidence:** medium in the findings; low in the coverage.

**Scope.** What research on teaching programming and discrete mathematics has found about machine-marked scrambled-line proof tasks, about how learners use an automatic checker, and about proof assistants as a way of learning.

**Why it is not a new field.** The scrambled-line proof task is built into at least one mainstream mathematics assessment tool (STACK), whose documentation does not cite the computing-education trials we found. Behaviour against a checker is treated in the standard feedback and tutoring-system literature. What remains is that mathematics-side readers may not find the computing venues, which one sentence fixes.

**Decision it could change.** Whether scrambled-line proof tasks are used at all, and as what (a cheap check after reading, or practice for writing). Whether a check of a learner's proof at the desk (H20) is free, rate-limited or costly.

**Findings that survived both attacks.**

- In a randomised trial with 332 students of discrete mathematics, ordering prewritten proof lines (Proof Blocks) took 11.1 minutes against 43.4 for writing proofs. No difference was detected on a written induction test a week later (p=0.76). This does not show equal learning: the same two problems were used three times, no equivalence test was run, and the authors say the learning may have come from the reading. *[controlled study; undergraduates; bears on H20, H22; sources: Poulsen2023]*
- Two follow-up trials are inconclusive, not evidence of no effect. In one (201 analysed), a control that read the chapter and did off-topic tasks gained 25.7 points against 32.0 and 35.0 for on-topic Proof Blocks; neither difference was significant (p=0.348 and 0.114), and the test had a floor. That text is an anonymised draft with one internal inconsistency in group sizes. The 2024 trial, seen as an abstract only, found Proof Blocks alone gave the smallest gains. *[controlled study; undergraduates; bears on H20, H22; sources: PoulsenDistractors2023, Poulsen2024]*
- When a third-year software course changed its grader rules to penalise regressions, graded teams submitted about half as often (48% fewer) and 83 students, about a third, said they tested more themselves. The average grade fell from 92% to 82%. The earlier term had a 12-hour wait between checks, and several rules changed at once, so the study does not isolate the penalty and does not compare against an unlimited checker. Learning was not measured. *[observation; undergraduates; bears on H20, H19; sources: Baniassad2021]*

**Set aside.** The proposed second sentence for B on proof assistants was rejected: that strand is already in B's own journal and in sources E and K reach. The claim that reading, explaining and writing are separable skills was dropped on the challenger's report that it did not replicate in a large sample; that study was not located again in the refutation pass, so treat the claim as unresolved.

##### Candidates whose sentence goes to field I

#### 3.1.21 Long-lived religious and scholastic traditions of intensive daily text study

**Verdict.** Not added. The evidence is description of practice with no measure of understanding, so it cannot settle a decision. It goes to I as a pointer, and its study-partner question is R's. **Coverage test:** partly checked; the shared search budget ran out before I itself was tested. **Confidence:** low.

**Scope.** What communities that study a hard body of texts for hours a day over years (Tibetan Geluk monastic training, yeshiva paired study and page-a-day Talmud cycles, monastic reading) do to keep the practice going, and how well any of it is evidenced.

**Why it is not a new field.** All three findings below concern Tibetan Geluk method and debate. No source on yeshiva study, page-a-day cycles or monastic reading was opened; that part of the sentence for I rests on scouts' notes alone. The traditions are also held up partly by obligation, standing and public completion, which the platform's audience clause and its no-streaks proposal rule out, so the match with the fixed audience stops at hours and years. A second-wave case study of one long-lived study community would fit better than a field report.

**Decision it could change.** Whether the platform offers a study partner, set hours, or optional fixed cycles with marked completions as supports for daily study over years. This would temper the hypothesis that nothing is ever completed (H13).

**Findings that survived both attacks.**

- A reviewer of a first-person book by a scholar who trained for fifteen years reports that Tibetan Geluk training has monks memorise the root text first, then work on it through the teacher's commentary and through debate. Commentary comes in layers of rising ease, ending in monastery manuals that 'gained an almost canonical status'. The source does not give a strict three-step order, the claim that memorised text 'permeates' thinking is the author's own, and nothing measures understanding. *[expert testimony; other: Tibetan Buddhist scholastic monks, known through a book review; bears on H1, H5, H15; sources: Edelglass2005, Dreyfus2003]*
- The same review sets limits. Debate there 'is not, however, a search for certain knowledge', a general claim stands if no counterexample is offered, teachers disagree on whether debate is inquiry, dissent is punished, most monks never took the course, and it ends in examinations and degrees. The review also quotes the author saying debate aims at 'greater understanding' and a spirit of inquiry, so it is more favourable to debate as practice than the limits alone suggest. *[expert testimony; other: Tibetan Buddhist scholastic monks, known through a book review; bears on H20, H22; sources: Edelglass2005]*
- No study seen measures understanding after any of these methods against solitary study. Controlled comparisons of classroom teaching under the paired-study name do exist, mostly Korean. The one opened covered 63 nursing undergraduates over five weeks: self-directed learning rose (p = .033), with no difference in critical thinking (p = .524) or learning commitment (p = .969). It tests a classroom discussion method, not years of paired text study. *[our own inference; other: the state of the literature; the one trial opened studied nursing undergraduates; bears on H24; sources: YangChung2023]*

**Set aside.** The challenger rejected method and library shape as the reason to study these traditions (memorise first, layered commentary, disputation as a test). The sources cannot support them, and fields A, B, E and G hold the evidence that could. It also set aside the pair-programming study and the paired-study vocabulary as supporting no decision.

##### Candidates whose sentence goes to field K

#### 3.1.22 What each check on machine-written mathematics actually catches

**Verdict.** Not added. Covered by K as worded: "pipelines for AI-written and machine-checked content at scale" leads to statement fidelity, which K's own sources treat as central. Unlike R, the question is stated (H10), so a sentence suffices, and K owns the ruling. **Coverage test:** checked in the refutation pass from the pipeline literature itself. **Confidence:** medium.

**Scope.** What a proof assistant, an AI reviewer and a human reviewer each catch in machine-written mathematics, and so what "machine-checked" and "reviewed" may claim.

**Why it is not a new field.** Three of its four strands already sit in the standard literature of existing letters: statement fidelity in K, E and M, overreliance on AI and biased AI judges in H, and how reliably people judge proofs in B and G. The remainder is a short list of search terms from other professions with weak evidence. What is missing is an owner, and one sentence in K's brief supplies that.

**Decision it could change.** What the three content states (draft, machine-checked, reviewed by a human) are allowed to claim, and the protocol by which each is earned. This bears on H8, H10 and H20.

**Findings that survived both attacks.**

- A proof assistant certifies that a formal statement is proved, not that the statement says what the prose says. A 2026 audit ran static checkers over about 10,300 problem entries in 13 variants of five Lean benchmarks (forks counted separately) and reports 4,833 findings, 398 with a machine-checkable certificate of unprovability or vacuity; more than half of the certified issues come from one benchmark, and the authors warn that the counts are not error rates. In three verified software systems, 16 bugs were found, none in the verified code itself: 11 in the unverified layer around it, 3 in the verification tools (two of which let incorrect programs verify) and 2 in specifications. *[observation; other: Lean benchmark datasets and formally verified software systems; bears on H8, H10, H20; sources: Yang2024, LeanBenchAudit2026, Fonseca2017]*
- In one 2026 benchmark, all seven AI judges tested passed between 38% and 75% of machine-written proofs that expert graders had failed (score below 0.9 on a six-point scale, which includes partial credit); five of the seven lay between 38% and 46%. On pass or fail, every judge false-passed far more often than it false-failed (38% to 75% against 2.5% to 12%). Preference for proofs from the judge's own model family was negligible (-0.014 to +0.033). *[observation; other: large language models judging upper-undergraduate to early-graduate proofs; bears on H10, H20; sources: QEDBench2026]*
- Experts who double-graded about 10% of over 5,000 machine-written proofs agreed on correctness 90.4% of the time; the best AI judge reached 89.3%. This is agreement, not accuracy, on competition problems where most proofs were wrong. Among mathematicians, standards of validity differ at the margin: 8 were unanimous on 6 of 8 proofs, and 109 split on one calculus proof. *[observation; other: expert graders of machine-written competition proofs; mathematicians; bears on H10, H22; sources: OpenProofCorpus2025, Weber2008, Inglis2013]*

**Set aside.** The human-factors strand is rejected as evidence: the prevalence effect has no supported transfer from visual search to reading proofs, the verify-against-independent result is one unopened study, and code-review comment shares do not measure detection. The learner-side question, what learners infer from a 'machine-checked' or 'reviewed' label, goes to H as a note (section 4).

### 3.2 Candidates judged from the scouts' notes alone

These 22 candidates were not given a deep read or a challenge. The verdicts are provisional: each rests on one scout's search, and several rest on recall. "Note" means the candidate is not a field but a sentence is suggested for an existing brief.

| # | Candidate | Verdict | Nearest letter | Reason, and any note for a brief | Sources and how read |
|---|---|---|---|---|---|
| 3.2.1 | The science of curiosity and self-directed exploration | covered | I, P | It is about how learners choose what to look at next, which I and P already ask. The evidence is short laboratory tasks and browsing, not years of study. | Ten, A., Kaushik, P., Oudeyer, P.-Y., Gottlieb, J. (2021). Humans monitor learning progres (search snippet only); Lydon-Staley, D. M., Zhou, D., Blevins, A. S., Zurn, P., Bassett, D. S. (2021). Hunters, b (search snippet only); infed.org, 'Self-direction in learning' and 'Allen Tough, learning projects and lifelong l (search snippet only) |
| 3.2.2 | Sociology of curriculum knowledge (Bernstein, Legitimation Code Theory) | rejected: weak evidence | none | Frameworks and vocabulary with no tested findings for proof-based mathematics. One search only, so the rejection is shallow. | Maton, K. (2013). Making semantic waves: A key to cumulative knowledge-building. Linguisti (search snippet only) |
| 3.2.3 | Knowledge organisation in library and information science | note | E | It gives models of what counts as 'one work' and a history of classifying mathematics, but no findings about learning and nothing at the level of theorems or proofs. Note for E: include library and information science on work identity and on the classification of mathematics. | IFLA Study Group on the Functional Requirements for Bibliographic Records (1998), and the  (search snippet only); 'Axiomatizing FRBR: An Exercise in the Formal Ontology of Cultural Objects' (digital human (search snippet only); Fraser, C. 'Mathematics in classification systems', in Hjorland & Gnoli (Eds.), ISKO Encyc (summary only (fetch tool)) |
| 3.2.4 | Grain size of the learner model (knowledge components found from data) | note | G | Inside G. Note for G: do not assume the library unit is the measurement unit; report how grain size is chosen and tested. The central sources were recalled, not opened. | Koedinger, K. R., Corbett, A. T., & Perfetti, C. (2012). The Knowledge-Learning-Instructio (search snippet only); Cen, H., Koedinger, K., & Junker, B. (2006). Learning Factors Analysis: A general method f (recalled, not opened); Koedinger, K. R., Stamper, J. C., McLaughlin, E. A., & Nixon, T. (2013). Using data-driven (recalled, not opened); diSessa, A. A. (1993). Toward an epistemology of physics. Cognition and Instruction, 10(2- (recalled, not opened) |
| 3.2.5 | Applied ontology and ontology engineering | covered | E | E covers structured mathematical knowledge. No findings about learning are known to us. The rejection rests on one search and on memory. | Kohlhase, M. (2006). OMDoc: An open markup format for mathematical documents (Springer LNA (search snippet only); Guarino, N., & Welty, C. (2002). Evaluating ontological decisions with OntoClean. Communic (recalled, not opened) |
| 3.2.6 | Note systems and personal knowledge management (slip-boxes, linked notes) | rejected: weak evidence | none | A targeted search found no controlled study of atomic linked notes against any outcome. It concerns the learner's own notes more than the library's units. | Search results of this session on atomic notes and note-taking outcomes, including a book  (search snippet only); Matuschak, A., & Nielsen, M. (2019). How can we develop transformative tools for thought?  (recalled, not opened); Blair, A. M. (2010). Too Much to Know: Managing Scholarly Information before the Modern Ag (recalled, not opened) |
| 3.2.7 | Mathematical problem solving, heuristics and problem posing | note | B | A sub-topic of B. Note for B: include problem-solving research (heuristics, metacognitive control) and problem posing. Seen at snippet level only. | Schoenfeld, A. H. (1985). Mathematical Problem Solving. Academic Press. (Also Schoenfeld 1 (search snippet only); Cai, J., Hwang, S., Jiang, C., and Silber, S. (2015). Problem-posing research in mathemati (search snippet only) |
| 3.2.8 | Generative learning: self-explanation, writing-to-learn, learning by teaching | covered | A, B | Standard in A; the experiment on self-explanation of proofs sits under B. | Hodds, M., Alcock, L., and Inglis, M. (2014). Self-explanation training improves proof com (summary only (fetch tool)); Graham, S., Kiuhara, S. A., and MacKay, M. (2020). The effects of writing on learning in s (search snippet only); Kobayashi, K. (2019). Learning by preparing-to-teach and teaching: a meta-analysis. Japane (search snippet only) |
| 3.2.9 | General epistemology of understanding | note | D | D's wording covers it and its authors already cite it. Note for D: name the general epistemology of understanding, not only the philosophy of mathematics. It can sharpen definitions; it cannot settle a design question. | Stanford Encyclopedia of Philosophy, entry 'Understanding', first published 6 May 2021 (au (summary only (fetch tool)); Avigad, J.: 'Understanding proofs' (in The Philosophy of Mathematical Practice, 2008) and  (search snippet only) |
| 3.2.10 | Concept inventories, misconception diagnostics, comparative judgement | covered | G, B | Covered. One caution for G: comparative judgement ranks pieces of work against each other, which sits awkwardly with the proposal that nothing compares learners. | Melhuish, K. (2015). The design and validation of a group theory concept inventory. Doctor (search snippet only); Mejia-Ramos, J. P., Lew, K., de la Torre, J., Weber, K. (2017). Developing and validating  (search snippet only); Davies, B., Alcock, L., Jones, I. (2020). Comparative judgement, proof summaries and proof (search snippet only) |
| 3.2.11 | Reading a learner's documents as evidence or as a target (H21) | covered | K, E | The target half is pipeline engineering under K and E. The evidence half has no research base we could find beyond credit-for-prior-learning schemes, which are about credentials. | Pan, L., Li, C., Li, J., Tang, J. (2017). Prerequisite Relation Learning for Concepts in M (abstract only) |
| 3.2.12 | Legal education and the case method | rejected: weak evidence | none | Long practice with little outcome evidence known to us; its one transferable question (cases before principles) is O's. Law was not searched and the one source tried was blocked, so this rests on recall alone. | Shulman LS. Signature pedagogies in the professions. Daedalus 2005;134(3):52-59. (recalled, not opened); Sullivan WM, Colby A, Wegner JW, Bond L, Shulman LS. Educating Lawyers: Preparation for th (recalled, not opened) |
| 3.2.13 | Semiotic registers, multiple representations and diagrams | note | O, G | A real axis the list omits, but it sits beside O and feeds G. Note for O: ask whether understanding requires moving between representations (symbolic, verbal, diagrammatic, formal) of the same object. Note for G: include exercises that convert between representations. | Duval, R. (2006). A cognitive analysis of problems of comprehension in a learning of mathe (abstract only); Larkin, J. H. and Simon, H. A. (1987). Why a diagram is (sometimes) worth ten thousand wor (abstract only); Landy, D. and Goldstone, R. L. (2007). How abstract is symbolic thought? Journal of Experi (abstract only); Marghetis, T. and Núñez, R. (2013). The motion behind the symbols: A vital role for dynami (abstract only) |
| 3.2.14 | Writing studies: writing-to-learn and the rhetoric of exposition | covered | G, A, C | Covered. The one firm finding seen is a small effect in school pupils that does not depend on the kind of writing. | Graham, S., Kiuhara, S. A. and MacKay, M. (2020). The effects of writing on learning in sc (abstract only) |
| 3.2.15 | Embodied cognition, gesture and conceptual metaphor | rejected: weak evidence | none | For advanced mathematics we reached one small observational study and a theoretical book. No finding shows that a design choice changes what adult learners understand. Not searched in depth. | Marghetis, T., & Nunez, R. (2013). The motion behind the symbols: A vital role for dynamis (abstract only); Lakoff, G., & Nunez, R. E. (2000). Where Mathematics Comes From: How the Embodied Mind Bri (recalled, not opened) |
| 3.2.16 | Neuroscience of advanced mathematics (brain imaging of mathematicians) | rejected: fails the inclusion test | none | It locates expert processing in the brain and does not compare ways of learning. Nothing in it could change any of the five things the inclusion test names. | Amalric, M., & Dehaene, S. (2016). Origins of the brain networks for advanced mathematics  (summary only (fetch tool)) |
| 3.2.17 | Creativity research and discovery before instruction | covered | A, B, C, N | Productive failure is A's; creativity, defining and conjecturing are B's, C's and N's. Note for A: test H18 against the productive-failure literature by name. | Sinha, T., & Kapur, M. (2021). When problem solving followed by instruction works: Evidenc (abstract only); Sriraman, B. (2004). The characteristics of mathematical creativity. The Mathematics Educa (recalled, not opened) |
| 3.2.18 | Problem and puzzle construction as a science | note | G | A sub-topic of G and of the design question on exercises. Note for G: search AI, HCI and games venues for automatic problem generation and difficulty prediction. No evidence on proof exercises was found. | Pelanek, R. Difficulty Rating of Sudoku Puzzles: An Overview and Evaluation. arXiv:1403.73 (summary only (fetch tool)); Gulwani, S. Example-Based Learning in Computer-Aided STEM Education. Microsoft Research te (abstract only); Alur, D'Antoni, Gulwani, Kini, Viswanathan. Automated Grading of DFA Constructions. IJCAI  (summary only (fetch tool)); Andersen, Gulwani, Popovic. A trace-based framework for analyzing and synthesizing educati (recalled, not opened) |
| 3.2.19 | Sequencing as optimisation (reinforcement learning, bandits, recommenders) | covered | G | Covered by G's learner-model literature. Note for G: read the 2019 review of learned against theory-driven sequencing in full. | Doroudi, Aleven, Brunskill. Where's the Reward? A Review of Reinforcement Learning for Ins (abstract only) |
| 3.2.20 | Transfer-of-learning pessimism and the expertise-reversal effect | covered | A | Standard in A. Note for A: ask what evidence there is that practising a proof technique in one area transfers to another, as H3 and H20 assume. | Sala, G., Gobet, F. (2017). Does far transfer exist? Negative evidence from chess, music,  (abstract only); Wikipedia, 'Expertise reversal effect' (tertiary; read for the definition and reference li (summary only (fetch tool)); Kalyuga, S. (2007). Expertise reversal effect and its implications for learner-tailored in (recalled, not opened); Macnamara, B. N., Hambrick, D. Z., Oswald, F. L. (2014). Deliberate practice and performan (recalled, not opened) |
| 3.2.21 | Over-scaffolding, automation complacency and skill loss from AI help | covered | H, J | Covered by H. Note for H: separate studies of unguarded assistants from studies of assistants designed to withhold answers. | Kosmyna, N., Hauptmann, E., Yuan, Y. T., et al. (2025). Your brain on ChatGPT: accumulatio (abstract only); Bastani, H., Bastani, O., Sungu, A., Ge, H., Kabakci, O., Mariman, R. (2025). Generative A (recalled, not opened); Bainbridge, L. (1983). Ironies of automation. Automatica 19(6), 775-779. (recalled, not opened) |
| 3.2.22 | New Math and Bourbaki-inspired reform; Realistic Mathematics Education; APOS; concept image; olympiad culture; lesson study | covered or rejected | O, B, C | New Math and Realistic Mathematics Education are O's; APOS and concept image are B's; mathematical circles are C's. Olympiad competition conflicts with the fixed audience. Lesson study is a way for school teachers to improve lessons and fails the inclusion test. | Wikipedia, 'New Math' (seen through WebFetch summary), citing Kline (1973) Why Johnny Can' (summary only (fetch tool)); Wikipedia, 'Lesson study' (seen through WebFetch summary). (summary only (fetch tool)); Davidovich, Pushkar and Chekanov, Matematicheskii analiz v 57-i shkole, MCCME (as above). (summary only (fetch tool)) |

## 4. Changes proposed to existing fields

**These sentences amend the list.** Each closes a gap where a letter as worded would probably pass a topic over. They should go to the owner for veto with R, and be copied into each letter's ticket before the field reports start. We suggest the orchestrating session does both, since nothing in the vision statement says who applies them.

**No letter is split or merged.** Two were considered.

- **A** carries the question of the unit of study (Q in section 2) in one combined sentence, plus one sentence on retention over decades.
- **G** receives five sentences. Four (from 3.1.15 to 3.1.18) concern what the profile may claim, which is G's core question, so it is not carved out as Q was. Read 3.1.16 first; it frames the other three. The two sentences on exercise forms (3.1.19, 3.1.20) go to the design question on exercises, with a copy to G. The vision statement does not say how G's field report and the two design questions divide the work. We suggest G takes learner models and measurement and cites the design questions for the rest; the owner should confirm.

| Letter | From | Sentence to add to the brief |
|---|---|---|
| A | 3.1.1 to 3.1.4, Q | Besides memory techniques, cover learning from expository text and hypertext, the decomposition of a complex skill (whole-task design, part-task training, separate-then-joined elements and their reversal with expertise), learning by comparison, and learner control (the learner control principle in the Cambridge Handbook of Multimedia Learning, and the meta-analyses of Karich and others 2014, Carolan and others 2014 and Landers and Reddock 2017, read in full). Answer three questions: should the small unit the library stores (H4) also be the unit a learner studies, and does the library need connecting text or long-form routes beside it; should practice of a technique apart from whole proofs (H3) come before, beside or after whole proofs as expertise grows; and should free choice of order (H14) widen as the profile shows knowledge of an area? Treat the scouting report's summaries of these literatures as leads to be re-read, not as findings. |
| A | 3.1.5 | Treat retention over years and decades as its own question, not an extension of spacing experiments lasting weeks: read the naturalistic studies and reviews (Bahrick 1984; Bahrick and Hall 1991 in full; Conway and others 1991; Semb and Ellis 1994; Custers 2010; relearning savings) and report how much survives disuse, how far that depends on depth of original learning, whether revisiting keeps it, and whether adults know what they still know. |
| A, B, C, G, H, I, J | R (fallback) | The hypotheses assume a learner with no teacher or partner. Report what the person opposite the learner does in your material, and whether anything stands in for them. |
| B | 3.1.6 | Treat fluency in the written language of proof as a topic in its own right: the conventions and register of proof writing, and, as an open question on which this scouting found no study, whether reading proofs and writing them are separate skills. One small study has borrowed second-language categories of corrective feedback; grade anything so borrowed as analogy. |
| B | 3.1.7 | Cover what undergraduates and mathematicians do at an impasse in proving (the stuck-point and impasse-recovery studies from 2015 on), follow their citations into the experimental incubation literature, grade it by replication and by distance from proofs worked on over days, including null results on mathematical tasks, and say whether the desk should offer a hint, a prompt towards a productive action, or setting the problem aside (H18, H20). |
| B | 3.1.8 | Include the institutional strand of university mathematics didactics (the anthropological theory of the didactic). Report what little is known about how the content of standard programmes was selected and rewritten (its own authors call these studies not very numerous), whether two parts of its model that our unit kinds lack (a type of task, and a stated scope for each technique) are worth adding, and whether any of it has evidence beyond case and document analysis for adults. |
| B | 3.1.9 | Treat mathematicians' accounts of how they find proofs, choose techniques and frame definitions as self-report that may leave out the decisions: say where studies that observe mathematicians at work (think-aloud, task-based, eye-movement) agree or disagree with what they say they do. Note briefly what the knowledge-elicitation literature found (search terms: cognitive task analysis, knowledge elicitation, expert blind spot), without carrying its surgical percentages over to mathematics. |
| B | Q | Report the studies that vary how a proof is presented (linear, structured in levels with the main idea first, cut into annotated steps) and what each did to comprehension, since these are the nearest direct tests of H4 and H6. |
| C | 3.1.10 | Include the genetic and original-source teaching traditions (Klein, Toeplitz's "genesis, not history", Freudenthal's guided reinvention, Jahnke's close reading of sources, and primary-source projects in undergraduate proof courses), grade them as testimony unless a university-level outcome study is found, and keep two designs apart, a cleaned-up genesis used to introduce a definition or theorem and historical material attached after a unit is learned, saying what each implies for H5, H7 and H18. |
| C | 3.1.11 | Include the Russian problem-sheet tradition ("listki", Konstantinov's system in the Moscow mathematical classes), described almost only in Russian, in which theory is met as a sequence of problems the learner solves alone, writes up and then defends one to one; and the Moore method and its descendants, where comparison studies exist. Report what practitioners credit to the sheets themselves and what only the conversation supplied, the costs they state, and what the correspondence-school use of sheets with a written preface shows about the method without the conversation. |
| C | 3.1.7 | Mathematicians' testimony on leaving a problem and returning to it belongs here; grade it as testimony. |
| C | 3.1.9 | Treat mathematicians' own accounts as self-report that may leave out the decisions; B holds the studies that observe them at work. |
| D | 3.1.12 | Include how mathematical results are certified in practice: the empirical studies of what referees and readers check, what gaps they accept, how far mathematicians agree that a proof is valid, when they rely on unchecked results, and what is known about error in published work (starting points: Geist, Loewe and Van Kerkhove on peer review; Mejia-Ramos and Weber's survey of 54 mathematicians; Andersen's interviews; Greiffenhagen 2024). Say what transfers to the review of textbook-level and AI-written units, and pass that to K, which owns the ruling on what a 'reviewed by a human' state may claim (H10, H11). |
| E | 3.1.13 | Test H11 and H10/H15 against network analyses of formal libraries and mathematical reference works: say which graph (compiler dependencies, explicit or human-authored "uses" edges, cross-references) and which measure could carry "importance" or stand in for prerequisites, report whether any such ranking or edge set has been checked against a human reference, such as the undergraduate syllabus list already mapped to Mathlib declarations, and say plainly where none has. |
| E | 3.1.14 | Also cover, briefly, programs that generate definitions and conjectures and score their interest (AM, Graffiti and its descendants, HR, theory-exploration tools inside proof assistants such as IsaCoSy, Hipster and QuickSpec, and recent learned systems). Say whether any stated criterion of interest has been checked against what mathematicians single out, separately for theorems and for definitions, and whether a program's record with mathematicians belongs to its rule or to the person who chose what to announce. |
| G | 3.1.11 | Cover judging understanding by follow-up questions that depend on the learner's last answer (oral examination, the defence of a written solution), not only finished written proofs, and say what such questioning catches that written work misses (H22). |
| G | 3.1.15 | Treat the learner's own judgment as a candidate source of evidence: say what weight a self-report may carry in the profile (H22, H21), using the metacomprehension literature and the literature on self-evaluation of ability against performance (start from Zell and Krizan 2014); say whether 'statement fully intelligible' in H15 can be self-judged or must follow a produced explanation, separating relative from absolute accuracy; and state that neither has been measured for proofs. (Open-learner-model and confidence-testing work was seen as search snippets only and may add nothing.) |
| G | 3.1.16 | Treat H22 as an interpretation to be argued, not assumed: write out the chain from observed work, to the judgement of that work, to the unit, to later retention, to the engine's decision (Kane; evidence-centred design), and say in what form each profile claim can be defended (a number, an ordered level, or a dated record, with "no evidence" as a state), including the disputed question of whether such attributes are quantities (Michell; Borsboom and Mellenbergh's reply). |
| G | 3.1.17 | State a sampling rule for the profile (how many varied tasks, on how many occasions, before anything is claimed), using generalizability theory and its task-sampling literature, and say separately what holds for a claim about one unit and for a claim about an area. Read case specificity and progress testing in health-professions assessment as instances whose evidence comes from examined trainees and reaches this audience only by inference. |
| G | 3.1.18 | Ask whether the connections a learner holds between units can be measured directly (concept-map scoring, relatedness ratings scaled into networks, sorting by underlying idea); say whether any link-level measure adds validity beyond unit-level mastery, captures a stated reason or only association, depends on whose reference structure is used, and can be probed locally in a library of thousands of units; and compare this with inferring a connection from ordinary work on tasks that need both units. This bears on what evidence H17's record can rest on. |
| H | 3.1.22 | Say what learners infer from a 'machine-checked' or 'reviewed' label on a unit, and whether it changes how closely they read. |
| I | 3.1.21 | Include the long-lived communities that sustain hours of daily text study over years (yeshiva and lay page-a-day Talmud study, Tibetan Geluk scholastic training, monastic reading; sources to be found, since none on the first and third was opened). Report what holds the practice up (a study partner, set hours, a public fixed cycle, marked completions), what is known about drop-out and about depth lost to pace, and for each support whether it works through obligation, standing or public completion, which the platform rules out, or through something the platform could offer. Treat all of it as precedent, not as evidence of effect. |
| J | Q | Say whether technique is practised before, beside or after whole pieces in each craft, and whether that changes with expertise (H3). |
| K | 3.1.22 | For each check in the content pipeline (formal check, AI review, human review), say what it has been measured to catch on machine-written mathematics: how a formal statement is shown to match the prose; how far two graders agree when a sample is double-graded, and what miss rate any check shows against an independent ground truth on mostly-correct material (we found no such measurement); and whether a reviewer who works independently before seeing a draft catches more than one who verifies it (we found no usable study). K owns the ruling on what each content state may claim, taking findings from D, H and the design question on judging proofs. |
| Design question on exercises (copy to G) | 3.1.19 | Under exercise forms that need no judging, cover classification, matching and sorting trials as practice and as measurement (leads, of which only the first was read: Kellman, Massey and Son 2010, read in part; Rau 2015, abstract only; problem-sorting tasks, source to be found). Say whether controlled evidence shows such trials transfer to producing mathematics or track understanding in adults at proof level, and report what evidence there is for or against using response time in a mastery rule; do not assume either answer. |
| Design question on exercises (copy to G) | 3.1.20 | Search the computing-education venues (SIGCSE, ICER, ITiCSE, ACM Transactions on Computing Education) for controlled studies of machine-marked scrambled-line tasks (Parsons problems, Proof Blocks) used as practice for writing, and of how learners use an automatic checker when a check is free, rate-limited or penalised; say for each study whether learning was measured, who was studied, and whether a grade was at stake, since this audience has none. |

Section 3.2 holds shorter notes for the briefs of A, B, D, E, G, H and O.

**Things only a prototype can settle,** found on the way: whether one structured elicitation with a mathematician recovers technique knowledge that written sources lack (3.1.9); whether learners use a free proof checker as a crutch (3.1.20); and whether any of this holds for the fixed audience at all.

**One change to the grading scheme.** The report criteria grade evidence by who was studied: school pupils, undergraduates or mathematicians. The platform's own audience, adults who direct their own study, is not on that list, and almost no evidence about them was found. We suggest adding "self-directed adults" as a fourth population, so that every report shows how little of its evidence comes from them.

## 5. Sources

**How to read the labels.** The ticket asks for two grades: read in full, or abstract or summary only. We use six, because the tools made finer distinctions matter.

- **read in full**: an agent saw the whole raw text.
- **read in part**: an agent saw part of the raw text, for example some sections of a PDF.
- **summary only (fetch tool)**: the page was fetched through a tool that returns a model's account of the page, not the page.
- **abstract only**, **search snippet only**, **recalled, not opened**: as they say.

In the ticket's terms, only "read in full" counts as read in full. Everything else is "abstract or summary only", except that "read in part" means the passage relied on was seen. Across the sources listed here, 5 were read in full and 94 in part; 56 were abstracts, 3 were tool summaries, 14 were search snippets and 5 were recalled.

**Flag.** "Matters; could not be read" marks a source the case leans on that nobody could open. The owner may wish to fetch these.

**Counts.** Section 5 lists 159 sources (a source cited under two entries is counted twice). 5 read in full, 86 read in part, 3 summary only (fetch tool), 46 abstract only, 15 search snippet only, 4 recalled, not opened. 28 are flagged. The sources in table 3.2 are scouts' own notes and are not counted here.

### Sources for R (section 2)

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Springer1999 | Springer, Stanne and Donovan (1999). Effects of small-group learning on undergraduates in science, mathematics, engineering, and technology: a meta-analysis. Review of Educational Research 69(1), 21-51. <https://www2.math.upenn.edu/~pemantle/active-papers/springer-stanne-donovan.pdf> | read in part |  |
| Lou2001 | Lou, Abrami and d'Apollonia (2001). Small group and individual learning with technology: a meta-analysis. Review of Educational Research 71(3), 449-521. <https://clixplatform.tiss.edu/softwares/Reseach_data/Reseach_data_backup_HDD_20170601/Research%20data/miz_std_baseline/readings/small-group%20and%20individual%20learning-Meta-analysis.pdf> | read in part |  |
| VanLehnSlides | VanLehn (about 2012). Intelligent tutoring systems for online learning. Lecture slides by the review's author, reproducing its table of pairwise comparisons. <https://quality.mit.edu/files/2012/01/Quality-Symposium-Kurt-VanLehn.pdf> | read in part |  |
| VanLehn2011 | VanLehn (2011). The relative effectiveness of human tutoring, intelligent tutoring systems, and other tutoring systems. Educational Psychologist 46(4), 197-221. <https://eric.ed.gov/?id=EJ946764> | search snippet only | matters; could not be read |
| Kobayashi2019 | Kobayashi (2019). Interactivity: a potential determinant of learning by preparing to teach and teaching. Frontiers in Psychology 9, 2755. <https://doi.org/10.3389/fpsyg.2018.02755> | read in part |  |
| Kobayashi2019meta | Kobayashi (2019). Learning by preparing-to-teach and teaching: a meta-analysis. Japanese Psychological Research. Reported in a search result as 28 studies, with effects of 0.35 for preparing to teach and 0.56 for teaching. <https://doi.org/10.1111/jpr.12221> | search snippet only |  |
| Lachner2022 | Lachner, Hoogerheide, van Gog and Renkl (2022). Learning-by-teaching without audience presence or interaction: when and why does it work? Educational Psychology Review. <https://doi.org/10.1007/s10648-021-09643-4> | search snippet only | matters; could not be read |
| ChiWylie2014 | Chi and Wylie (2014). The ICAP framework: linking cognitive engagement to active learning outcomes. Educational Psychologist 49(4), 219-243. <https://csi.asu.edu/wp-content/uploads/2018/01/ChiWylie2014ICAP.pdf> | read in part |  |
| Hodds2014 | Hodds, Alcock and Inglis (2014). Self-explanation training improves proof comprehension. Journal for Research in Mathematics Education 45(1). Author's manuscript. <https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf> | read in part |  |
| EvansDietrich2022 | Evans and Dietrich (2022). Inquiry-based mathematics education: a call for reform in tertiary education seems unjustified. arXiv:2206.12149. A critical review. <https://arxiv.org/abs/2206.12149> | read in part |  |
| Laursen2014 | Laursen, Hassi, Kogan and Weston (2014). Benefits for women and men of inquiry-based learning in college mathematics: a multi-institution study. Journal for Research in Mathematics Education 45(4). Known here only through Evans and Dietrich's account and a search result. | search snippet only | matters; could not be read |
| Johnson2020 | Johnson and others (2020). Inquiry and gender inequity in the undergraduate mathematics classroom. Journal for Research in Mathematics Education. Known here only through Evans and Dietrich's account and a search result. | search snippet only | matters; could not be read |
| Alcock2020 | Alcock, Hernandez-Martinez, Patel and Sirl (2020). Study habits and attainment in undergraduate mathematics: a social network analysis. Journal for Research in Mathematics Education 51(1). <https://doi.org/10.5951/jresematheduc.51.1.0026> | abstract only | matters; could not be read |
| Burgoyne2019 | Burgoyne, Nye, Macnamara, Charness and Hambrick (2019). The impact of domain-specific experience on chess skill: reanalysis of a key study. American Journal of Psychology 132(1), 27-38. Reanalyses Charness, Tuffiash, Krampe, Reingold and Vasyukova (2005), which was not opened. <https://englelab.gatech.edu/articles/2019/Burgoyne_et_al_2019_AJP.pdf> | read in part |  |
| EricssonHarwell2019 | Ericsson and Harwell (2019). Deliberate practice and proposed limits on the effects of practice on the acquisition of expert performance. Frontiers in Psychology 10, 2396. Read by an earlier scout for its quotation of Ericsson and Charness (1994); not reopened. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6824411/> | read in part |  |
| MacnamaraMaitra2019 | Macnamara and Maitra (2019). The role of deliberate practice in expert performance: revisiting Ericsson, Krampe and Tesch-Romer (1993). Royal Society Open Science. <http://dx.doi.org/10.1098/rsos.190327> | read in part |  |
| KarauWilliams1993 | Karau and Williams (1993). Social loafing: a meta-analytic review and theoretical integration. Journal of Personality and Social Psychology 65(4), 681-706. <https://doi.org/10.1037/0022-3514.65.4.681> | abstract only |  |
| Mullen1991 | Mullen, Johnson and Salas (1991). Productivity loss in brainstorming groups: a meta-analytic integration. Basic and Applied Social Psychology 12(1). <https://doi.org/10.1207/s15324834basp1201_1> | abstract only |  |
| MarionThorley2016 | Marion and Thorley (2016). A meta-analytic review of collaborative inhibition and postcollaborative memory. Psychological Bulletin 142(11), 1141-1164. <https://doi.org/10.1037/bul0000071> | abstract only |  |
| Hannay2009 | Hannay, Dyba, Arisholm and Sjoberg (2009). The effectiveness of pair programming: a meta-analysis. Information and Software Technology 51(7), 1110-1122. Read by an earlier scout; not reopened. <https://typeset.io/pdf/the-effectiveness-of-pair-programming-a-meta-analysis-lroktlaqoa.pdf> | read in part |  |
| Kirschner2011 | Kirschner, Paas and Kirschner (2011, online 2010). Task complexity as a driver for collaborative learning efficiency: the collective working-memory effect. Applied Cognitive Psychology. <https://doi.org/10.1002/acp.1730> | abstract only |  |
| Retnowati2017 | Retnowati, Ayres and Sweller (2017). Can collaborative learning improve the effectiveness of worked examples in learning mathematics? Journal of Educational Psychology. <https://doi.org/10.1037/edu0000167> | abstract only |  |
| Kirschner2018 | Kirschner, Sweller, Kirschner and Zambrano (2018). From cognitive load theory to collaborative cognitive load theory. International Journal of Computer-Supported Collaborative Learning 13(2), 213-233. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6435105/> | read in part |  |
| Zhang2017 | Zhang, Allon and Van Mieghem (2017). Does social interaction improve learning outcomes? Evidence from field experiments on massive open online courses. Manufacturing and Service Operations Management 19(3), 347-367. <https://doi.org/10.1287/msom.2016.0615> | abstract only |  |
| Tough1971 | Tough (1971). The Adult's Learning Projects. Ontario Institute for Studies in Education. Read by an earlier scout (two pages as images); not reopened. <http://ieti.org/tough/books/alp.htm> | read in part |  |
| Brookfield1980 | Brookfield (1980). Independent Adult Learning. PhD thesis, University of Leicester. Abstract seen by an earlier scout; not reopened. <https://figshare.le.ac.uk/articles/thesis/Independent_Adult_Learning/10107698> | abstract only | matters; could not be read |
| Davidovich2008 | Davidovich, Pushkar and Chekanov (2008). Mathematical analysis at School 57: a four-year course (in Russian). Moscow: MCCME. Preface and the chapter on teaching read by an earlier scout; not reopened. <https://old.mccme.ru//free-books//57/davidovich.pdf> | read in part |  |
| Kent2010 | Kent (2010). A theory of havruta learning. Journal of Jewish Education 76(3), 215-245. Abstract seen by an earlier scout; not reopened. <https://doi.org/10.1080/15244113.2010.501499> | abstract only |  |
| Kent2018 | Kent (2018). A theory of havruta learning (adapted reprint), chapter 12 in an edited volume, Academic Studies Press. An excerpt read by an earlier scout; not reopened. <https://doi.org/10.1515/9781618117700-014> | read in part |  |
| Iannone2020 | Iannone, Czichowsky and Ruf (2020). The impact of high stakes oral performance assessment on students' approaches to learning: a case study. Educational Studies in Mathematics 103(3), 313-337. Read by an earlier scout; not reopened. <https://researchonline.lse.ac.uk/id/eprint/103050/4/Iannone2020_Article_TheImpactOfHighStakesOralPerfo.pdf> | read in part |  |
| Kestin2025 | Kestin and others (2025). AI tutoring outperforms in-class active learning: an RCT introducing a novel research-based design in an authentic educational setting. Scientific Reports. <https://pmc.ncbi.nlm.nih.gov/articles/PMC12179260/> | search snippet only |  |
| Bastani2025 | Bastani and others (2025). Generative AI without guardrails can harm learning: evidence from high school mathematics. Proceedings of the National Academy of Sciences 122(26). <https://papers.ssrn.com/abstract=4895486> | search snippet only |  |
| KameiAshworth2021 | Kamei and Ashworth (2021). Peer learning in teams and work performance: evidence from a randomized field experiment. MPRA Paper 111157 (working paper). Read by an earlier scout; not reopened. <https://mpra.ub.uni-muenchen.de/111157/1/MPRA_paper_111157.pdf> | read in part |  |
| NokesMalach2019 | Nokes-Malach, Zepeda, Richey and Gadgil (2019). Collaborative learning: the benefits and costs. Chapter 20 in Dunlosky and Rawson (eds), The Cambridge Handbook of Cognition and Education, 500-527. Chapter summary and the book's contents list read; chapter 21 is 'Self-Explaining'. <https://doi.org/10.1017/9781108235631.021> | abstract only |  |
| Thurn2023 | Thurn, Edelsbrunner, Berkowitz, Deiglmayr and Schalk (2023). Questioning central assumptions of the ICAP framework. npj Science of Learning 8, 49. Read in the refutation pass. <https://www.nature.com/articles/s41539-023-00197-4> | read in part |  |

### Sources for Q and for 3.1.1 to 3.1.4 (section 2)

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Costa2022 | Costa, Miranda and Melo (2022). Four-component instructional design (4C/ID) model: a meta-analysis on use and effect. Learning Environments Research 25(2), 445-463. Accepted manuscript. <https://repositorio.iscte-iul.pt/bitstream/10071/23015/1/article_81383.pdf> | read in part |  |
| Lim2009 | Lim, Reiser and Olina (2009). The effects of part-task and whole-task instructional approaches on acquisition and transfer of a complex cognitive skill. Educational Technology Research and Development 57, 61-77. <https://doi.org/10.1007/s11423-007-9085-y> | abstract only | matters; could not be read |
| Wickens2013 | Wickens, Hutchins, Carolan and Cumming (2013). Effectiveness of part-task training and increasing-difficulty training strategies: a meta-analysis approach. Human Factors 55(2), 461-470. <https://doi.org/10.1177/0018720812451994> | abstract only | matters; could not be read |
| Healy2014 | Healy, Kole and Bourne (2014). Training principles to advance expertise. Read by a challenger from the PubMed Central copy; journal details not given in the working file. | read in part |  |
| Pollock2002 | Pollock, Chandler and Sweller (2002). Assimilating complex information. Learning and Instruction 12(1), 61-86. Indexer's abstract. <https://doi.org/10.1016/s0959-4752(01)00016-0> | abstract only |  |
| Blayney2010 | Blayney, Kalyuga and Sweller (2010). Interactions between the isolated-interactive elements effect and levels of learner expertise: experimental evidence from an accountancy class. Instructional Science 38, 277-287. The working file had a search snippet; the abstract was read as raw text from an open index in this session. No sample size or effect size is in it. <https://doi.org/10.1007/s11251-009-9105-x> | abstract only |  |
| Sommerhoff2021 | Sommerhoff, Kollar and Ufer (2021). Supporting mathematical argumentation and proof skills: comparing the effectiveness of a sequential and a concurrent instructional approach to support resource-based cognitive skills. Frontiers in Psychology 11, 572165. Its introduction is also the only text read here that sets out the case for cutting skills into components. <https://pmc.ncbi.nlm.nih.gov/articles/PMC7858258> | read in part |  |
| McNamara1996 | McNamara, Kintsch, Songer and Kintsch (1996). Are good texts always better? Interactions of text coherence, background knowledge, and levels of understanding in learning from text. Cognition and Instruction 14(1), 1-43. The dossier had the abstract; the challenger read the Experiment 2 method and results in an author-hosted copy. <https://doi.org/10.1207/s1532690xci1401_1> | read in part |  |
| OReilly2007 | O'Reilly and McNamara (2007). Reversing the reverse cohesion effect: good texts can be better for strategic, high-knowledge readers. Discourse Processes 43(2), 121-152. The dossier read the abstract; the challenger reports the effect sizes from an author-hosted copy, and the file does not make clear how much of it was read, so the lower label is given. <https://doi.org/10.1080/01638530709336895> | abstract only |  |
| Ozuru2009 | Ozuru, Dempsey and McNamara (2009). Learning and Instruction 19, 228-242. A study of text cohesion, prior knowledge and reading skill with biology texts; the working file does not give the title. | read in part |  |
| Salmeron2005 | Salmeron, Canas, Kintsch and Fajardo (2005). Reading strategies and hypertext comprehension. Discourse Processes 40(3), 171-191. <https://www.uv.es/lasalgon/papers/2005_DP.pdf> | read in part |  |
| Salmeron2006 | Reading strategies and prior knowledge in learning from hypertext. Memory and Cognition (2006), doi 10.3758/bf03193262. Authors not given in the working file. The abstract does not say whether reading strategies were assigned. <https://doi.org/10.3758/bf03193262> | abstract only |  |
| Hypertext2018 | Comprehension and navigation of networked hypertexts. Journal of Computer Assisted Learning (2018), doi 10.1111/jcal.12243. Authors not given in the working file. <https://doi.org/10.1111/jcal.12243> | abstract only |  |
| DeStefano2007 | DeStefano and LeFevre (2007). Cognitive load in hypertext reading: a review. Computers in Human Behavior 23(3), 1616-1641. A narrative review. Read by nobody; open indexes hold no abstract. <https://doi.org/10.1016/j.chb.2005.08.012> | search snippet only | matters; could not be read |
| Karich2014 | Karich, Burns and Maki (2014). Updated meta-analysis of learner control within educational technology. Review of Educational Research 84(3), 392-410. <https://doi.org/10.3102/0034654314526064> | abstract only | matters; could not be read |
| Carolan2014 | Carolan, Hutchins, Wickens and Cumming (2014). Costs and benefits of more learner freedom: meta-analyses of exploratory and learner control training methods. Human Factors 56(5), 999-1014. <https://pubmed.ncbi.nlm.nih.gov/25141602/> | abstract only |  |
| LandersReddock2017 | Landers and Reddock (2017). A meta-analytic investigation of objective learner control in web-based instruction. Journal of Business and Psychology 32, 455-478. The working file labels it abstract only, but nobody saw the abstract as raw text: a scout saw it through a fetch tool and the verifier saw matching fragments in search results. Label lowered for that reason. <https://doi.org/10.1007/s10869-016-9452-y> | summary only (fetch tool) | matters; could not be read |
| ScheiterLC | The learner control principle in multimedia learning. Chapter 21 in the Cambridge Handbook of Multimedia Learning. The author link on the publisher's page names Scheiter; edition and year not seen. One challenger read the abstract on the publisher's page; another had a search snippet. | abstract only |  |
| Alfieri2011 | Alfieri, Nokes and Schunn (2011). Aligning the structural components across learning tasks of case comparisons. Conference abstract, Society for Research on Educational Effectiveness (ERIC ED528947). Text and Tables 2, 4 and 5 read; Table 3 could not be extracted. Source of the figures d = .60, .37 and .23. <https://files.eric.ed.gov/fulltext/ED528947.pdf> | read in part |  |
| Alfieri2013 | Alfieri, Nokes-Malach and Schunn (2013). Learning through case comparisons: a meta-analytic review. Educational Psychologist 48(2), 87-113. Source of the figure d = 0.50. <https://doi.org/10.1080/00461520.2013.775712> | abstract only | matters; could not be read |
| Gentner2003 | Gentner, Loewenstein and Thompson (2003). Learning and transfer: a general role for analogical encoding. Journal of Educational Psychology 95(2), 393-408. <https://groups.psych.northwestern.edu/gentner/papers/GentnerLoewensteinThompson03.pdf> | read in part |  |
| WWC2015 | Institute of Education Sciences, What Works Clearinghouse (2015). Teaching strategies for improving algebra knowledge in middle and high school students. Practice guide. Recommendation 3 and Appendix D read. | read in part |  |
| Durkin2017 | Durkin, Star and Rittle-Johnson (2017). Using comparison of multiple strategies in the mathematics classroom: lessons learned and next steps. ZDM Mathematics Education 49. Author manuscript. <https://cdn.vanderbilt.edu/t2-my/my-prd/wp-content/uploads/sites/3147/2020/01/Comparison_ZDM_1-31-17_NoFieldCodes.pdf> | read in part |  |
| RittleJohnsonStar2007 | Rittle-Johnson and Star (2007). Does comparing solution methods facilitate conceptual and procedural knowledge? An experimental study on learning to solve equations. Journal of Educational Psychology 99(3), 561-574. Not opened by anyone; its figures here come from the practice guide and the authors' later papers. | recalled, not opened | matters; could not be read |
| MelhuishLewHicks | Melhuish, Lew and Hicks. Comparing student proofs to explore a structural property in abstract algebra. Author manuscript; journal and year not checked. A lesson description with four undergraduates and no outcome measure. <https://par.nsf.gov/servlets/purl/10298535> | read in part |  |
| PollockThesis2000 | Pollock (2000). Assimilating complex information. PhD thesis, University of New South Wales. Read in the refutation pass. <https://doi.org/10.26190/unsworks/19783> | read in part |  |
| Fuller2011 | Fuller, Mejia-Ramos, Weber and others (2011). Comparing structured proofs with ordinary proofs for comprehension. Found by search in the refutation pass; not opened. | search snippet only |  |

### Sources for 3.1.5 Retention of studied knowledge over years and decades of disuse

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Conway1991 | Conway, Cohen and Stanhope (1991). On the very long-term retention of knowledge acquired through formal education. Journal of Experimental Psychology: General, 120(4), 395-409. <https://users.cs.northwestern.edu/~paritosh/papers/KIP/ConwayLongTermRetention.pdf> | read in part |  |
| Bahrick1984 | Bahrick (1984). Semantic memory content in permastore: fifty years of memory for Spanish learned in school. Journal of Experimental Psychology: General. | abstract only |  |
| SembEllis1994 | Semb and Ellis (1994). Knowledge taught in school: what is remembered? Review of Educational Research. | abstract only |  |
| BahrickHall1991 | Bahrick and Hall (1991). Lifetime maintenance of high school mathematics content. Journal of Experimental Psychology: General, 120(1), 20-33. <https://doi.org/10.1037/0096-3445.120.1.20> | abstract only | matters; could not be read |
| EdWeek1991 | Education Week (9 January 1991). Psychologist examines retention of mathematical knowledge (interview). <https://www.edweek.org/education/psychologist-examines-retention-of-mathematical-knowledge/1991/01> | read in full |  |
| Willingham2015 | Willingham (2015). Do students remember what they learn in school? American Educator, Fall 2015, 33-38. <https://es.aft.org/sites/default/files/ae_fall2015willingham.pdf> | read in part |  |
| RohrerTaylor2006 | Rohrer and Taylor (2006). The effects of overlearning and distributed practise on the retention of mathematics knowledge. Applied Cognitive Psychology, 20, 1209-1224. <https://gwern.net/doc/www/uweb.cas.usf.edu/f3db157e6865f52ea1c6a9a798ef6ef3d90f20cc.pdf> | read in part |  |
| Custers2010 | Custers (2010). Long-term retention of basic science knowledge: a review study. Advances in Health Sciences Education 15, 109-128. <https://doi.org/10.1007/s10459-008-9101-y> | abstract only |  |

### Sources for 3.1.6 Second-language acquisition, and the language of proof

| Key | Source | How it was read | Flag |
|---|---|---|---|
| LewMejiaRamos2019 | Lew and Mejia-Ramos (2019). Linguistic conventions of mathematical proof writing at the undergraduate level. Journal for Research in Mathematics Education 50(2). <https://doi.org/10.5951/jresematheduc.50.2.0121> | abstract only |  |
| Moore2018 | Moore, Byrne, Hanusch and Fukawa-Connelly (2018). Student interpretations of written comments on graded proofs. International Journal of Research in Undergraduate Mathematics Education. | summary only (fetch tool) |  |
| Kremmel2023 | Kremmel et al. (2023). Unknown vocabulary density and reading comprehension: replicating Hu and Nation (2000). Language Learning 73(4). <https://eprints.lancs.ac.uk/id/eprint/210922> | read in part |  |
| Schmitt2011 | Schmitt, Jiang and Grabe (2011). The percentage of words known in a text and reading comprehension. Modern Language Journal 95(1). <https://www.lextutor.ca/cover/papers/schmitt_etal_2011.pdf> | read in part |  |
| HuNation2000 | Hu and Nation (2000). Unknown vocabulary density and reading comprehension. Reading in a Foreign Language 13(1). <https://nflrc.hawaii.edu/rfl/item/43> | recalled, not opened | matters; could not be read |
| Hamada2020 | Hamada (2020). Using meta-analysis and propensity score methods to assess treatment effects in extensive reading. Frontiers in Psychology 11. <https://pmc.ncbi.nlm.nih.gov/articles/PMC7188915> | read in part |  |
| ERMeta2025 | Sangers, van der Sande, Welie, Dobber and van Steensel (2025). Learning a language through reading: a meta-analysis of studies on the effects of extensive reading on second and foreign language learning. Educational Psychology Review. <https://doi.org/10.1007/s10648-025-10068-6> | abstract only |  |
| DeKeyser1997 | DeKeyser (1997). Beyond explicit rule learning: automatizing second language morphosyntax. Studies in Second Language Acquisition 19(2). <https://doi.org/10.1017/S0272263197002040> | abstract only |  |

### Sources for 3.1.7 Being stuck on a proof, and setting a problem aside to return later

| Key | Source | How it was read | Flag |
|---|---|---|---|
| SioOrmerod2009 | Sio and Ormerod (2009). Does incubation enhance problem solving? A meta-analytic review. Psychological Bulletin, 135(1), 94-120. <https://gwern.net/doc/psychology/writing/2009-sio.pdf> | read in part |  |
| Shaw2020 | Shaw (2020). Creative problem-solving in mathematics: immersion, impasse, incubation, and insight. Doctoral dissertation, eScholarship item 9rc8113q. | abstract only | matters; could not be read |
| Gable2019 | Gable, Hopper and Schooler (2019). When the muses strike: creative ideas of physicists and writers routinely occur during mind wandering. Psychological Science, 30(3), 396-404. <https://metalab.psych.ucsb.edu/media/92> | read in part |  |
| Savic2015 | Savic (2015). The incubation effect: how mathematicians recover from proving impasses. Journal of Mathematical Behavior, 39, 67-78. <https://doi.org/10.1016/j.jmathb.2015.06.001> | search snippet only | matters; could not be read |

### Sources for 3.1.8 Didactic transposition and praxeologies: what rewriting does to mathematics

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Chevallard2019 | Chevallard, Y. (2019). Introducing the anthropological theory of the didactic. Hiroshima Journal of Mathematics Education 12, 71-114. <https://www.jasme.jp/hjme/download/05_Yves%20Chevallard.pdf> | read in part |  |
| BoschWinslow2020 | Bosch, M. and Winslow, C. (2020). The external didactic transposition of mathematics at university level. Educacao Matematica Pesquisa 22(4), 373-386. <https://revistas.pucsp.br/index.php/emp/article/download/49188/pdf/147878> | read in full |  |
| ICME13Tertiary | Biza, I., Giraldo, V., Hochmuth, R., Khakbaz, A. and Rasmussen, C. (2016). Research on Teaching and Learning Mathematics at the Tertiary Level. ICME-13 Topical Surveys, Springer. <https://link.springer.com/chapter/10.1007/978-3-319-41814-8_1> | read in part |  |

### Sources for 3.1.9 How much experts leave out when they describe their own methods

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Sullivan2014 | Sullivan, Yates, Inaba, Lam, Clark (2014). The use of cognitive task analysis to reveal the instructional limitations of experts in the teaching of procedural skills. Academic Medicine 89(5):811-816. <https://doi.org/10.1097/ACM.0000000000000224> | abstract only |  |
| TofelGrehl2013 | Tofel-Grehl, Feldon (2013). Cognitive task analysis-based training: a meta-analysis of studies. Journal of Cognitive Engineering and Decision Making 7(3):293-304. <https://scispace.com/pdf/cognitive-task-analysis-based-training-a-meta-analysis-of-2f4wpk4sxt.pdf> | read in part |  |
| Edwards2021 | Edwards et al. (2021). Meta-analysis of cognitive task analysis-based training in surgery (12 studies, random-effects). BJS Open. Exact title not recorded in the working file. <https://doi.org/10.1093/bjsopen/zrab122> | read in part |  |
| Feldon2010bio | Feldon, Timmerman, Stowe, Showman (2010). Translating expertise into effective instruction: the impacts of cognitive task analysis on lab report quality and student retention in the biological sciences. Journal of Research in Science Teaching 47(10):1165-1185. <https://doi.org/10.1002/tea.20382> | abstract only |  |
| Feldon2010psych | Feldon (2010). Do psychology researchers tell it like it is? A microgenetic analysis of research strategies and self-report accuracy along a continuum of expertise. Instructional Science 38(4):395-415. <https://digitalcommons.usu.edu/itls_facpub/353> | abstract only |  |
| InglisAlcock2012 | Inglis and Alcock (2012). Expert and novice approaches to reading mathematical proofs. Journal for Research in Mathematics Education 43(4), 358-390. | search snippet only | matters; could not be read |

### Sources for 3.1.10 History of mathematics as a guide to teaching order and selection

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Glaubitz2011 | Glaubitz, M. R. (2011). The Use of Original Sources in the Classroom: Theoretical Perspectives and Empirical Evidence. Proceedings of ESU 6, 373-381. <https://bibnum.publimath.fr/ACF/ACF08036.pdf> | read in full |  |
| Jankvist2007 | Jankvist, U. T. (2007). Empirical research in the field of using history in mathematics education: Review of empirical studies in HPM2004 & ESU4. Nordic Studies in Mathematics Education 12(3), 83-105. <https://ncm.gu.se/wp-content/uploads/2020/06/12_3_083106_jankvist.pdf> | read in part |  |

### Sources for 3.1.11 Theory met as problem sheets and defended in one-to-one conversation

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Davidovich2008 | Davidovich, Pushkar and Chekanov (2008). Matematicheskii analiz v 57-i shkole. Chetyrekhgodichnyi kurs. Moscow: MCCME. In Russian. <https://old.mccme.ru//free-books//57/davidovich.pdf> | read in part |  |
| KovaldjiKanelBelov2015 | Kovaldji and Kanel-Belov (2015). Zanyatiya po matematike: listki i dialog. Matematicheskoe prosveshchenie, ser. 3, no. 19. arXiv:1502.01893. In Russian. <https://arxiv.org/abs/1502.01893> | read in part |  |
| Neretin2021 | Neretin (2021). Nikolay Konstantinov and the Konstantinov system. Matematicheskoe obrazovanie 2021, 3(99). arXiv:2110.03621. In Russian, with an English abstract. <https://arxiv.org/abs/2110.03621> | read in part |  |
| Iannone2020 | Iannone, Czichowsky and Ruf (2020). The impact of high stakes oral performance assessment on students' approaches to learning: a case study. Educational Studies in Mathematics 103(3), 313-337. <https://researchonline.lse.ac.uk/id/eprint/103050/4/Iannone2020_Article_TheImpactOfHighStakesOralPerfo.pdf> | read in part |  |

### Sources for 3.1.12 How mathematical results are certified and passed on between people

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Greiffenhagen2024 | Greiffenhagen, C. (2024). Checking correctness in mathematical peer review. Social Studies of Science 54(2), 184-209. <https://ira.lib.polyu.edu.hk/bitstream/10397/106709/1/Greiffenhagen_Checking_Correctness_Mathematical.pdf> | read in part |  |
| Inglis2013 | Inglis, Mejia-Ramos, Weber and Alcock (2013). On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2), 270-282. <https://doi.org/10.1111/tops.12019> | abstract only | matters; could not be read |
| Lamport2019 | Lamport, L. (2019). Errors in Proofs: A Correction and Further Data. Web page. <https://lamport.azurewebsites.net/tla/proof-statistics.html> | read in full |  |

### Sources for 3.1.13 Network science of mathematical knowledge: computing importance or prerequisites from a graph

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Li2026 | Li, Peng, Severini, Shafto (2026). The Network Structure of Mathlib. arXiv:2604.24797v2. <https://arxiv.org/abs/2604.24797> | read in part |  |
| KaliszykUrban2014 | Kaliszyk, Urban (2014). Learning-assisted Theorem Proving with Millions of Lemmas. arXiv:1402.3578. <https://arxiv.org/abs/1402.3578> | read in part |  |
| Berczi2025 | Berczi, Dong, Ju, Xu (2025). Connected Theorems: A Graph-Based Approach to Evaluating Mathematical Results. arXiv:2508.17596. <https://arxiv.org/abs/2508.17596> | read in part |  |
| MathlibUndergrad | Mathlib project. Undergraduate mathematics in Mathlib (web page listing syllabus topics linked to declarations). <https://mathlib.org/undergrad.html> | read in part |  |

### Sources for 3.1.14 Programs that make definitions and conjectures and score their interest

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Colton1999 | Colton, Bundy, Walsh (1999). Automatic Concept Formation in Pure Mathematics. Proceedings of IJCAI-99, 786-791. <https://www.ijcai.org/Proceedings/99-2/Papers/018.pdf> | read in part |  |
| DeLaVina_history | DeLaVina (about 2005). Some history of the development of Graffiti. <https://www.uhd.edu/documents/academics/sciences/history.pdf> | read in part |  |
| Tsoukalas2025 | Tsoukalas, Saha, Thakur, Reguyal, Chaudhuri (2025). Learning Interestingness in Automated Mathematical Theory Formation. arXiv:2511.14778, NeurIPS 2025. <https://arxiv.org/abs/2511.14778> | read in part |  |
| Gangloff2026 | Gangloff (2026). What makes a theorem interesting? Operationalizing interestingness for open-ended exploration. arXiv:2611.02905v1, unreviewed preprint. <https://arxiv.org/abs/2611.02905> | read in part |  |
| Yang2024pos | Yang, Poesia, He, Li, Lauter, Chaudhuri and Song (2024). Formal mathematical reasoning: a new frontier in AI. arXiv:2412.16075. <https://arxiv.org/abs/2412.16075> | read in part |  |

### Sources for 3.1.15 How accurately learners judge their own understanding, and what self-report is worth

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Yang2022 | Yang, Zhao, Yuan, Luo, Shanks. Mind the Gap between Comprehension and Metacomprehension: Meta-Analysis of Metacomprehension Accuracy and Intervention Effectiveness. Author-accepted manuscript; journal and year not confirmed. <https://discovery.ucl.ac.uk/10150804/2/Shanks_Mind%20the%20Gap%20Between%20Comprehension%20and%20Metacomprehension_AAM.pdf> | read in part |  |
| RozenblitKeil2002 | Rozenblit, Keil (2002). The misunderstood limits of folk science: an illusion of explanatory depth. Cognitive Science 26(5), 521-562. <https://pmc.ncbi.nlm.nih.gov/articles/PMC3062901/> | summary only (fetch tool) |  |
| JDM2023 | Three preregistered experiments on the illusion of explanatory depth (2023). Judgment and Decision Making 18:e24. Authors and title not recorded in the working file. | read in part |  |
| BeumannWegner2018 | Beumann, Wegner (2018). An outlook on self-assessment of homework assignments in higher mathematics education. arXiv:1707.05688v4. <https://arxiv.org/abs/1707.05688> | read in part |  |

### Sources for 3.1.16 Validity theory: what a learner profile is entitled to claim

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Hathcoat2013 | Hathcoat (2013). Validity semantics in educational and psychological assessment. Practical Assessment, Research and Evaluation 18(9). <https://files.eric.ed.gov/fulltext/EJ1015750.pdf> | read in part |  |
| CookEtAl2015 | Cook, Brydges, Ginsburg, Hatala (2015). A contemporary approach to validity arguments: a practical guide to Kane's framework. Medical Education 49(6). <https://pubmed.ncbi.nlm.nih.gov/25989405/> | abstract only |  |
| Kane2013 | Kane (2013). Validating the interpretations and uses of test scores. Journal of Educational Measurement 50(1), 1-73. | recalled, not opened | matters; could not be read |
| Borsboom2004 | Borsboom, Mellenbergh, van Heerden (2004). The concept of validity. Psychological Review 111(4), 1061-1071. | search snippet only | matters; could not be read |
| Davies2020 | Davies, Alcock, Jones (2020). Comparative judgement, proof summaries and proof comprehension. Educational Studies in Mathematics 105, 181-197. <https://discovery.ucl.ac.uk/10118849/1/Davies2020_Article_ComparativeJudgementProofSumma.pdf> | read in part |  |
| MejiaRamos2017 | Mejia-Ramos, Lew, de la Torre, Weber (2017). Developing and validating proof comprehension tests in undergraduate mathematics. Research in Mathematics Education 19(2). | search snippet only |  |
| Sinharay2010 | Sinharay (2010). How often do subscores have added value? Results from operational and simulated data. Journal of Educational Measurement 47(2), 150-174. <https://doi.org/10.1111/j.1745-3984.2010.00106.x> | abstract only | matters; could not be read |
| DoroudiBrunskill2017 | Doroudi, Brunskill (2017). The misidentified identifiability problem of Bayesian Knowledge Tracing. Proceedings of Educational Data Mining 2017. <https://files.eric.ed.gov/fulltext/ED596611.pdf> | read in part |  |
| BeckChang2007 | Beck, Chang (2007). Identifiability: a fundamental problem of student modeling. User Modeling 2007, LNCS 4511, 137-146. <https://link.springer.com/doi/10.1007/978-3-540-73078-1_17> | search snippet only |  |
| Michell2008 | Michell (2008). Is psychometrics pathological science? Measurement 6, 7-24. <https://errorstatistics.com/wp-content/uploads/2018/03/michell-2008-is-psychometrics-pathological-science.pdf> | read in part |  |
| BorsboomMellenbergh2004 | Borsboom, Mellenbergh (2004). Why psychometrics is not pathological: a comment on Michell. Theory and Psychology 14(1). It answers Michell's 2000 paper, not the 2008 one. | abstract only |  |
| Pelanek2017 | Pelanek (2017). Bayesian knowledge tracing, logistic models, and beyond: an overview of learner modeling techniques. User Modeling and User-Adapted Interaction 27, 313-350. <https://doi.org/10.1007/s11257-017-9193-2> | read in part |  |

### Sources for 3.1.17 Task sampling: how many varied observations a claim needs (generalizability theory, with health-professions assessment as an instance)

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Shavelson1993 | Shavelson RJ, Baxter GP, Gao X (1993). Sampling variability of performance assessments. CSE Technical Report 361, CRESST, UCLA. <https://cresst.org/wp-content/uploads/TECH361.pdf> | read in part |  |
| Norman2006 | Norman G, Bordage G, Page G, Keane D (2006). How specific is case specificity? Medical Education 40(7), 618-623. <https://doi.org/10.1111/j.1365-2929.2006.02511.x> | abstract only |  |
| Tio2016 | Tio RA, Schutte B, Meiboom AA, Greidanus J, Dubois EA, Bremers AJ (2016). The progress test of medicine: the Dutch experience. Perspectives on Medical Education 5(1), 51-55. <https://doi.org/10.1007/s40037-015-0237-1> | read in part |  |
| Kollster2026 | Kollster et al. (2026). Progress test in periodontology (30 items). European Journal of Dental Education. | abstract only |  |
| CecilioFernandes2017 | Cecilio-Fernandes et al. (2017). Crossover comparison of number-right and formula scoring on progress-test items. BMC Medical Education 17:192. | abstract only |  |
| Norman2010 | Norman G, Neville A, Blake JM, Mueller B (2010). Assessment steers learning down the right road: impact of progress testing on licensing examination performance. Medical Teacher 32(6), 496-499. <https://doi.org/10.3109/0142159X.2010.486063> | abstract only |  |
| Davis2006 | Davis DA, Mazmanian PE, Fordis M, Van Harrison R, Thorpe KE, Perrier L (2006). Accuracy of physician self-assessment compared with observed measures of competence: a systematic review. JAMA 296(9), 1094-1102. <https://doi.org/10.1001/jama.296.9.1094> | abstract only |  |
| ZellKrizan2014 | Zell and Krizan (2014). Metasynthesis of meta-analyses on self-evaluated and measured ability. Perspectives on Psychological Science. | search snippet only | matters; could not be read |

### Sources for 3.1.18 Direct measurement of the connections a learner holds between ideas

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Trumpower2010 | Trumpower, Sharara and Goldsmith (2010). Specificity of Structural Assessment of Knowledge. Journal of Technology, Learning, and Assessment 8(5). <https://ejournals.bc.edu/ojs/index.php/jtla/article/viewFile/1624/1468> | read in part |  |
| EvansJeong2023 | Evans and Jeong (2023). Concept maps as assessment for learning in university mathematics. Educational Studies in Mathematics 113, 475-498. <https://link.springer.com/doi/10.1007/s10649-023-10209-0> | abstract only | matters; could not be read |
| RuizPrimo1997 | Ruiz-Primo, Schultz and Shavelson (1997). Concept map-based assessment in science: two exploratory studies. CSE Technical Report 436. | read in part |  |

### Sources for 3.1.19 Perceptual learning: classification and matching trials that train seeing mathematical structure

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Kellman2010 | Kellman, Massey and Son 2010. Perceptual learning modules in mathematics. Topics in Cognitive Science 2(2):285-305. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6124488/> | read in part |  |
| Bufford2014 | Bufford, Mettler, Geller and Kellman 2014. The psychophysics of algebra expertise. Proceedings of the 36th Annual Meeting of the Cognitive Science Society, pp. 272-277. <https://kellmanlab.psych.ucla.edu/files/bufford_mettler_geller_kellman_2014.pdf> | read in part |  |
| Rau2015 | Rau 2015. Enhancing undergraduate chemistry learning by helping students make connections among multiple graphical representations. Chemistry Education Research and Practice 16(3):654-669 (volume and pages from memory). <https://pubs.rsc.org/en/content/articlehtml/2015/rp/c5rp00065c> | abstract only | matters; could not be read |
| KellmanKrasne2018 | Kellman and Krasne 2018. Accelerating expertise: perceptual and adaptive learning technology in medical learning. Medical Teacher 40(8):797-802. <https://kellmanlab.psych.ucla.edu/files/kellman_krasne_2018.pdf> | read in part |  |
| Krasne2020 | Krasne et al. 2020. Primary paper on the electrocardiogram perceptual and adaptive learning module (full citation not recorded in the working file). | abstract only |  |

### Sources for 3.1.20 Computing-education research on learning against an automatic checker

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Poulsen2023 | Poulsen, Gertner, Cosman, West, Herman (2023). Efficiency of Learning from Proof Blocks Versus Writing Proofs. SIGCSE 2023. <https://arxiv.org/abs/2211.09609> | read in part |  |
| PoulsenDistractors2023 | Poulsen, Cosman et al. (2023). Measuring the Impact of Distractors on Student Learning Gains while Using Proof Blocks. arXiv:2311.00792v1, anonymised draft. <https://arxiv.org/abs/2311.00792> | read in part |  |
| Poulsen2024 | Poulsen et al. (2024). Disentangling the Learning Gains from Reading a Book Chapter and Completing Proof Blocks Problems. SIGCSE 2024. <https://doi.org/10.1145/3626252.3630831> | abstract only | matters; could not be read |
| Baniassad2021 | Baniassad, Zamprogno, Hall, Holmes (2021). STOP THE (AUTOGRADER) INSANITY: Regression Penalties to Deter Autograder Overreliance. SIGCSE 2021. <https://www.cs.ubc.ca/~rtholmes/papers/sigcse_2021_baniassad.pdf> | read in part |  |
| TranMinh2025 | Tran Minh, Gonnord, Narboux (2025). Proof assistants for teaching: a survey. arXiv:2505.13472. <https://arxiv.org/abs/2505.13472> | read in part |  |
| ThomaIannone2021 | Thoma and Iannone (2021). Learning about Proof with the Theorem Prover LEAN: the Abundant Numbers Task. Int. J. Research in Undergraduate Mathematics Education 8. <https://ueaeprints.uea.ac.uk/id/eprint/81058/1/Published_Version.pdf> | read in part |  |
| STACKParsons | STACK documentation. Assessing Parsons problems and proofs. (One page, searched for two strings in the refutation pass.) <https://docs.stack-assessment.org/> | read in part |  |

### Sources for 3.1.21 Long-lived religious and scholastic traditions of intensive daily text study

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Edelglass2005 | Edelglass, W. (2005). Review of Dreyfus, The Sound of Two Hands Clapping. Journal of Buddhist Ethics, 12, 67-74. <https://blogs.dickinson.edu/buddhistethics/files/2010/04/edelglass-review.pdf> | read in full |  |
| Dreyfus2003 | Dreyfus, G. B. J. (2003). The Sound of Two Hands Clapping: The Education of a Tibetan Buddhist Monk. University of California Press. | recalled, not opened | matters; could not be read |
| YangChung2023 | Yang and Chung (2023). Trial of havruta-based teaching with nursing undergraduates. Journal of Korean Academic Society of Nursing Education, 29(4), 352-361. | read in part |  |
| WikipediaDafYomi | Wikipedia, 'Daf Yomi' (tertiary source, read 29 November 2026). <https://en.wikipedia.org/wiki/Daf_Yomi> | read in part |  |

### Sources for 3.1.22 What each check on machine-written mathematics actually catches

| Key | Source | How it was read | Flag |
|---|---|---|---|
| Yang2024 | Yang et al., 2024. Formal Mathematical Reasoning: A New Frontier in AI. arXiv:2412.16075. <https://arxiv.org/abs/2412.16075> | read in part |  |
| LeanBenchAudit2026 | Ammanamanchi, Bhat, Biderman, 2026. Faults in our formal benchmarking: dataset defects and evaluation failures in Lean theorem proving. arXiv:2606.29493. <https://arxiv.org/abs/2606.29493> | read in part |  |
| Fonseca2017 | Fonseca, Zhang, Wang, Krishnamurthy, 2017. An empirical study on the correctness of formally verified distributed systems. EuroSys. <https://www.cs.purdue.edu/homes/pfonseca/papers/eurosys2017-dsbugs.pdf> | read in part |  |
| QEDBench2026 | Gonzalez, Bavandpour, Ye, Zhang et al., 2026. QEDBench: quantifying the alignment gap in automated evaluation of university-level mathematical proofs. arXiv:2602.20629. <https://arxiv.org/abs/2602.20629> | read in part |  |
| OpenProofCorpus2025 | Dekoninck et al., 2025. Open Proof Corpus. arXiv:2506.21621. <https://arxiv.org/abs/2506.21621> | read in part |  |
| Weber2008 | Weber, 2008. How mathematicians determine if an argument is a valid proof. Journal for Research in Mathematics Education 39(4). <https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2008JRME).pdf> | read in part |  |
| Inglis2013 | Inglis, Mejia-Ramos, Weber, Alcock, 2013. On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2). <https://repository.lboro.ac.uk/articles/journal_contribution/On_mathematicians_different_standards_when_evaluating_elementary_proofs/9367433> | abstract only | matters; could not be read |

## 6. Objections and answers

### 6.1 The refutation pass on this report

When the draft was done, nine fresh agents that had not written it were each given one part and told to show it wrong, overstated or unsupported, under the ticket's own test. They covered the summary, Q, R, the 22 entries in three groups, the provisional rejections, a source audit, and completeness against the acceptance criteria. They re-opened sources where they could. Their objections, and what the report did about each, are below. Most were accepted: the draft overstated Q, its verdict labels hid how much was missing from the letters as worded, and several figures were quoted one-sidedly. "Accepted; corrected as the reviewer suggested" means the reviewer's fix was applied as given.

**Tally.** 88 objections: 80 accepted and corrected, 8 partly accepted.

| ID | Objection | Answer | Outcome |
|---|---|---|---|
| summary-1 | *serious, internal inconsistency.* The finding is an artefact of a bar stricter than the ticket's. The ticket asks whether the reports on A to P, as worded, would be led to answer the question. The summary itself says "a report written from a letter's one-line wording would probably pass over them". | Finding 1 now says most candidates are missing from the letters as worded and are repaired by amending the letters; the third test (enough for a report) is stated in section 2 as our own; the amendments go to the owner for veto. | accepted and corrected |
| summary-2 | *moderate, overstated.* Medium is too high and the sentence misdescribes what happened. By my count of the "Coverage test" lines, 14 are "not checked", 7 "partly checked" and 1 "checked by search". So one coverage verdict in 22 was properly checked, yet all 22 entries carry "Confidence: medium". | Each entry now gives one confidence for the findings and one for the coverage judgment, and says how coverage was checked. The refutation pass checked 13 of the 14 blocked coverage tests, mostly at snippet level. | accepted and corrected |
| summary-3 | *moderate, internal inconsistency.* Attacked from the other side, Q and R do not meet the report's own bar. Section 2 says of Q that its four parts were "each judged reachable from A's literature" and of R that "no evidence is missing from the list". That is exactly the condition under which the 22 clusters got a sentence and not a ticket. | Q is no longer proposed. R is kept because it rests on an assumption no hypothesis states, which is the difference from the sentences; its timing is flagged as the owner's call. | partly accepted |
| summary-4 | *minor, internal inconsistency.* Not true of Q. Section 7 step 3 says "One agent assembled Q from four clusters. R had never been tested as a whole, so it was given its own dossier and its own challenger." Q as a whole had no dossier-and-challenger pass. Only its four components were challenged, and under the stricter bar. | Summary rewritten; Q is no longer an addition. | accepted and corrected |
| summary-5 | *serious, overstated.* Overstated on all four legs, judged against the report's own section 2. (a) "A coherent order": the body says the order "was each reader's own choice", the manipulated overview "had no significant effect", and it grades the strand as observation. | Q's pattern rewritten: 'most strands', mixed results for knowledgeable learners, nothing on proofs, confidence low. | accepted and corrected |
| summary-6 | *serious, wrong.* Wrong as worded, and its source is untraceable. The claim rests on "a 2023 commentary read in part by the challenger" that has no key, title or URL in section 5. | Now 'no systematic test'; Thurn2023 added to section 5. | accepted and corrected |
| summary-7 | *moderate, overstated.* The figures are right but the application is our own inference and the confidence is too high. The slide table also has a row the report omits: substep-based tutoring 0.40 (26 comparisons), below step-based, which shows the ordering is not tidy. | Which tutoring row fits a proof checker is now stated as not established; the substep row added; confidence low. | accepted and corrected |
| summary-8 | *moderate, overstated.* The numbers are right but the framing misleads. The benchmark tested seven judges, not two. The table gives false-pass ("leniency") rates for all seven: 38.0%, 39.6%, 41.4%, 43.0%, 45.7%, 63.6% and 74.8%. | Now all seven judges, 38% to 75%, with the definition of a failed proof; tagged H10 and H20. | accepted and corrected |
| summary-9 | *moderate, overstated.* The figure is slightly misattributed and the conclusion does not follow from it. The 0.178 is the mean for the non-intervention effects (k = 243), not a pooled figure "across 115 studies"; the 115 studies yielded 502 effects, 259 of them from interventions (mean 0.332). | Moved to H15; relative accuracy stated; the H22 self-report is said to be unmeasured. | accepted and corrected |
| summary-10 | *moderate, overstated.* The paper says what the summary reports, but H11 does not say what the summary attacks. H11 reads "Importance is derived from the network, relative to a learner's goals". It names no graph and no measure, and it is relative to goals. | Heading is now 'sharpen'; H11 is called under-specified, with the paper's own qualifiers. | accepted and corrected |
| summary-11 | *minor, overstated.* The figure and the reading are faithful, but the step to H10 is our own inference and the summary does not say so. The 95 interviews were 87 with journal editors, skewed to high-ranking journals: they are editors' accounts of refereeing, not observed refereeing. | The step to textbook-level units is marked as our inference. | accepted and corrected |
| summary-12 | *moderate, internal inconsistency.* The count does not agree with the body. The source tables in section 5 hold four rows labelled "read in full": BoschWinslow2020, Glaubitz2011, Lamport2019 and Edelglass2005. | Counts are now computed by script from the final tables and stated at the head of section 5. | accepted and corrected |
| summary-13 | *minor, missing from the report.* The summary is about 608 words, over the 550-word page. Finding 3 gives no confidence at all, though criterion 1 asks for the confidence held; its three items rest on one unreviewed preprint, one meta-analysis read in part and one interview study, and deserve different grades. | Summary shortened; a confidence given for each item of finding 4; unknowns extended; sections 6.1 and 7 completed. It is still a little over 550 words. | partly accepted |
| summary-14 | *minor, internal inconsistency.* The table in section 4 does hold 18 rows for those eight letters, so the count matches. But 3.1.11 says "Two pointers are enough: the sentence above for C, and a second one for G asking it to cover judging by follow-up questions that depend on the learner's last answer". | The G sentence from 3.1.11 and the H note from 3.1.22 are now in section 4, and the count is computed from the table. | accepted and corrected |
| summary-15 | *minor, overstated.* Two of the six are less new than claimed. H5 already gives each theorem many proofs, H6 groups variants under one idea, and H20 has the system show "other approaches" after a learner's proof; the new element is only the explicit prompt to compare, and section 2 says "Nothing controlled was found on comparing proofs". | Both ideas reworded to name only the new part. | accepted and corrected |
| Q-1 | *serious, other.* Verdict. (c) holds: seven of the eight findings bullets misstate or leave out something in their own sources (details in the objections below). | Q is not proposed for a first-round ticket. A's sentence carries its question, with sentences for B and J, and it is recorded for the first synthesis. | accepted and corrected |
| Q-2 | *serious, already covered by A to P.* The argument that works for R does not work for Q. R rests on an assumption no hypothesis states. Q's question is stated: H4, H14, H15 and H16 are numbered, every report must name the hypotheses its findings bear on, and the loop stops only when no verdict on a hypothesis changes. So a synthesis is bound to rule on H4 and H14. | Accepted; section 2 now gives this reasoning. | accepted and corrected |
| Q-3 | *moderate, fails the inclusion test.* Premature, and it goes round a ruling. The owner fixed two design questions for the first round and put further design questions in the second wave. The 'added fields' rule gives a first-round report to a field. The report says Q is not a field and lists it as one 'because only an added item gets a ticket'. | Accepted; Q does not run in the first round. | accepted and corrected |
| Q-4 | *serious, overstated.* This is the line the owner reads, and it is stronger than section 2 allows. 'Limited choice helps a newcomer' has no measured support: both meta-analyses found about no average effect of learner control, and neither abstract reports prior knowledge as a moderator; the claim rests on a handbook chapter read as an abstract. 'Parts before wholes' holds for isolated elements with novices only, and is contradicted by the part-task meta-analysis (negative transfer when parts are performed together) and by the one proof study (weaker students gained most when the supports were taught together). 'No measured result' is false as worded (next objection). | Summary line replaced. | accepted and corrected |
| Q-5 | *serious, wrong.* False as worded, on the report's own sources. Salmeron2005 Experiment 2 found that high-knowledge undergraduates learned more from a low-coherence reading order; it is the last sentence of the paper's abstract. OReilly2007 found a benefit of the low-cohesion text for less-skilled, high-knowledge college readers. | Pattern rewritten: results for knowledgeable learners are mixed and small, with both studies named. | accepted and corrected |
| Q-6 | *moderate, unsupported.* 'Every strand' should be 'most'. For case comparison the pooled source says experience did not moderate the effect. For learner control neither meta-analysis reports an expertise moderator. | Now 'most strands', with the two exceptions named. | accepted and corrected |
| Q-7 | *moderate, wrong.* The benefit was found in two of the four experiments, not four. The two that showed it used novices. The two that did not used more knowledgeable apprentices, and those are the experiments with 25 and 18 participants. The correction strengthens the expertise point and halves the main effect. | Now two of four experiments, from the author's thesis, which is added to section 5. | accepted and corrected |
| Q-8 | *moderate, overstated.* Two faults. First, the reverse result does not rest only on the 1996 children. It recurred in undergraduates in OReilly2007 for less-skilled, high-knowledge readers, and in Salmeron2005 for reading order; the bullet reports only the half of OReilly2007 that favours cohesion. | The undergraduate recurrence of the reverse result is now reported; effect sizes we could not vouch for are removed. | accepted and corrected |
| Q-9 | *moderate, overstated.* The bullet leaves out the other half of the same interaction: high-knowledge readers understood more with the low-coherence order. It also does not say that the effect appeared on inference and association measures and not on text-based questions. The rest of the bullet is fair. | Both halves of the interaction now given, with cell sizes and measures. | accepted and corrected |
| Q-10 | *moderate, overstated.* The second sentence is defensible, since both arms worked on proof tasks. But the summary omits two things a reader needs from the only proof study. The authors build the study on the part-task and whole-task debate and call the two arms its analogues. | Exploratory split and the authors' framing added. | accepted and corrected |
| Q-11 | *moderate, internal inconsistency.* Three faults. The 98% is the authors' check that their instruction worked, not an outcome; the outcome is transfer, 48% against 19%, and the bullet omits it. Section 6.2 says of 48% and 19% that 'the numbers stand', but they no longer appear in the finding. | Transfer figures (48% against 19%) now given; conceptual gains described as sometimes present. | accepted and corrected |
| Q-12 | *minor, overstated.* The 37 studies cover two strategies, part-task training and increasing difficulty, so fewer than 37 bear on part-task training. | Rewritten from the abstract; 'tracking and flight tasks' deleted. | accepted and corrected |
| Q-13 | *moderate, missing from the report.* The search for direct evidence looks too narrow. B's own literature has studies of how the presentation unit of a proof affects comprehension: proofs rewritten in levels with the main idea first (Leron's structured proofs) tested against linear proofs, and proofs cut into annotated on-screen steps. | A sentence for B now asks for the proof-presentation studies; Fuller2011 added as snippet only. | accepted and corrected |
| Q-14 | *moderate, unsupported.* This cannot stand, whatever is decided about Q. Of the sources I re-opened, six summaries needed correction, three key meta-analyses were read only as abstracts, and the review of hypertext reading was read by nobody. A ruling built on this section without re-reading would carry its errors into 'The fundamental approach'. | A's sentence now says to treat the scouting summaries as leads to be re-read. | accepted and corrected |
| R-1 | *serious, unsupported.* The inference does not follow from the findings. (1) Every number cited is a test score after hours or weeks. The fixed aim is understanding kept up over years. None of the figures measures whether people keep studying. | Inference rewritten: short-term evidence only, nothing on persistence or on what written work can show; confidence low; brief says to re-read. | accepted and corrected |
| R-2 | *moderate, overstated.* The numbers are right but the mapping is asserted, not shown. A proof checker is not a step-level tutor in the review author's sense. | Mapping now stated as not established, with the reason. | accepted and corrected |
| R-3 | *moderate, overstated.* Overstated and unsourced. The commentary has no key in section 5, against the report's own rule that every claim is tied to a source. The two things attributed to it are accurate, but it speaks of the whole four-level ordering, says it is not itself a systematic review, and says the framework's review was selective. | Rewritten as 'no systematic test'; Thurn2023 added. | accepted and corrected |
| R-4 | *moderate, missing from the report.* The report gives the achievement figure and leaves out the persistence figure in the same table. For an audience defined by years of study, staying the course is the outcome that matters most, and it is the one place in R's sources where it is measured. | Persistence figure added, with its limit. | accepted and corrected |
| R-5 | *moderate, wrong.* The sentence mixes two regression models. The 0.45 and 0.20 come from a model in which group instruction is also a reliable predictor. The "little or nothing" for group instruction comes from a fuller model in which study time falls to 0.30 and is no longer the clear leader. | Both regression models now given separately. | accepted and corrected |
| R-6 | *minor, population mismatch.* The numbers are right. But the study has no listener, teacher or partner condition in the parts read, so it says nothing about what a learner alone goes without. It compares a trained solitary reader with an untrained one. | Caveat added: no listener condition; a stand-in, not what it stands in for. | accepted and corrected |
| R-7 | *minor, unsupported.* Two faults. First, the count is given one-sidedly: the same sentence in the source says 105 favoured groups and 15 were at zero, and the interval excludes zero. Second, the "later review" has no key in section 5, so the 0.45 cannot be checked. | Counts now given both ways; the unsourced 0.45 sentence deleted. | accepted and corrected |
| R-8 | *minor, internal inconsistency.* The report rejects these sources in one place and relies on them in another, for the same hypothesis. One of the two statements must change. | 3.1.4 now says the self-direction half is not a field and that its one observation is carried under R. | accepted and corrected |
| R-9 | *moderate, already covered by A to P.* This is argument (a), and it holds in part. Each of R's three decisions is attached to a line that is already written down. Decision 1 meets H20 and the proposal that "an ordinary sitting needs no live AI". | Paragraph softened; a hypothesis suggested to the owner; I added to the fallback; the G row on follow-up questions added. Not accepted: that R is therefore unnecessary, since the assumption stays unstated unless the owner adds it. | partly accepted |
| R-10 | *minor, missing from the report.* Most of the listed sources are never used, and the report does not say what they showed or why they were dropped. | A line now lists the sources not used and why. | accepted and corrected |
| entries-1-1 | *serious, missing from the report.* The brief sentence and the coverage argument lean on a study the report never opened and never lists. Section 5 has three rows for 3.1.5 (Conway, Bahrick 1984, Semb and Ellis). It has no row for Bahrick and Hall 1991, none for Custers 2010, and nothing on relearning savings or on whether revisiting preserves knowledge. | A finding from Bahrick and Hall 1991 added, marked as not opened; Custers 2010 added to section 5; the unnamed spacing paper removed. | accepted and corrected |
| entries-1-2 | *moderate, overstated.* The finding leaves out half of the paper's abstract. Memory for general facts and for research methods did not vary with the retention interval at all. The paper's own thesis is that the kind of knowledge and its structure decide whether there is any fall. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-1-3 | *moderate, overstated.* One-sided. The same paper reports that confidence and performance were positively related within the sample, and on one test confidence explained more retention variance than any other predictor. The paper also says confidence formed a separate factor. The report gives only the dissociation. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-1-4 | *minor, overstated.* Loose paraphrase. The authors expressly reject the idea that the grade was an insensitive measure ("It is difficult to see how a more sensitive measure could be devised"). | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-1-5 | *moderate, internal inconsistency.* The label does not match the entry's own reasoning. The candidate is second-language acquisition. The entry says the items "B and A would not reach (extensive reading, share of words known, the four strands) lack real findings for self-directed adults", and "Set aside" says they are "rejected as leads". | Verdict split: second-language acquisition rejected because its leads did not hold up on re-reading, not because of analogy; the language of proof covered by B. | accepted and corrected |
| entries-1-6 | *moderate, unsupported.* The sentence says more than the entry supports. No finding in 3.1.6 concerns transfer between reading and writing proofs. The only borrowing shown is feedback categories in one small study known from a tool summary. | B's sentence now asks the reading-writing question as open and names only the borrowing that was shown. | accepted and corrected |
| entries-1-7 | *minor, other.* Both rows can be completed. | Both citations completed. | accepted and corrected |
| entries-1-8 | *moderate, overstated.* Selective. The report's own main source lists a study on an insight mathematics puzzle with 20 minutes of preparation that did find an incubation effect, and its abstract says longer preparation gave a larger effect. Both point towards the proof case (long preparation), and the entry reports neither. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-1-9 | *moderate, unsupported.* The coverage claim and the brief sentence point at studies that have no row in section 5. A reader cannot tell which studies are meant or that nobody read them. | Savic 2015 now listed (all entry sources are now listed); coverage line updated; pointer to C added. | accepted and corrected |
| entries-1-10 | *moderate, internal inconsistency.* Three parts of this sentence are at odds with the report's own rulings. (1) 3.1.8 passes the programme-history question to the history candidate; 3.1.10 then drops it because "the decision it was meant to change is not in H11" and the claim "is our inference". The same question is nonetheless put to B here. | B's sentence for 3.1.8 rewritten; study-and-research paths cut. | accepted and corrected |
| entries-1-11 | *serious, population mismatch.* Wrong home letter, and the label contradicts the entry. The entry says coverage "could not be settled" and section 6.2 records that "a report on C would not reach this literature". So "covered by C" is not shown. | Verdict changed to 'not shown to be covered'; sentence moved to B with a pointer in C; Inglis and Alcock 2012 added, flagged. | accepted and corrected |
| entries-1-12 | *moderate, missing from the report.* The brief sentence does not carry the entry's own decision. The decision is about how the library is made (H3, H7, H11): are written sources enough to write technique units? The sentence asks only how far to trust mathematicians' accounts. | SD added; the elicitation step listed among things only a prototype can settle (section 4). The 298 against 314 discrepancy is left as a discrepancy between sources. | partly accepted |
| entries-1-13 | *minor, overstated.* Literally true but tilted. The author reports that tests for prior differences between the groups were negative, and that the experimental group did significantly better on both tests. The entry reports neither claim. It also should say that classes, not pupils, were allocated (seven and three), which is the stronger criticism. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-1-14 | *minor, unsupported.* The coverage ground is the scouts' own filing, not a check of C's literature. The brief sentence names undergraduate primary-source projects with no source in section 5. And the one college-level study counted among the "effectiveness studies" is, by its title, a study of attitudes. | Coverage now called the scouts' assignment; the college study now called a study of attitudes. The primary-source programme's evaluation was not added, since no copy was opened and no address recorded. | partly accepted |
| entries-1-15 | *moderate, internal inconsistency.* The promised sentence for G does not exist. Section 4's six G rows come from 3.1.15 to 3.1.20 and none asks about judging by follow-up questions. "The sentence above for C" refers to nothing above it. The teardown under F is asserted but recorded nowhere that the second-wave planner would see. | G row added; 'the sentence above' removed; the teardown recorded in section 7; the Moore method added to C's sentence as a lead, unsourced. | accepted and corrected |
| entries-1-16 | *minor, overstated.* Three details are trimmed in ways that matter for this audience. (1) The critics' phrase is self-teaching "under a teacher's guidance", and they add that it works for strong pupils who can work alone while beginners may be put off; a footnote calls an unmodified sheet ineffective for average pupils. | All three details added. The scouts' label for the Davidovich book in table 3.2 is left as the scout gave it; section 5 holds the checked label. | accepted and corrected |
| entries-1-17 | *moderate, other.* Two faults. First, "medium" confidence is asserted on a test that was not run. I ran one search per entry; four of the five coverage claims now hold at snippet level and the entry lines should say so, with their evidence. Second, "too thin to fill a report" and "the strict bar" are grounds the ticket does not contain. | Coverage lines updated with the snippet-level checks; verdicts now name the part of the test failed, with the third test marked as ours. | accepted and corrected |
| entries-2-1 | *serious, overstated.* The conclusion is drawn about a different thing from the one measured. The 0.18 is how well people rank their comprehension of short texts they have just read. H22's "what the learner reports" is a statement of what a person has studied and knows. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-2 | *moderate, overstated.* H11 as worded says "Importance is derived from the network, relative to a learner's goals". It does not say raw in-degree on Mathlib's compiler graph. The finding rules out one naive measure on one graph; it does not cut against the hypothesis as worded. The entry also leaves out two qualifiers from the same paper. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-3 | *moderate, overstated.* The entry says the transfer from refereeing new research papers to reviewing library units is the report's own inference. The summary states the conclusion without that label, under a heading that says the finding cuts against H10 "as worded". H10 says only that content "is reviewed". | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-4 | *moderate, internal inconsistency.* The ticket judges "missing" by whether a report on the letter as worded would be led to the question. Finding 1 and section 7 both admit it would not. By the ticket's own test these six topics are missing from the list as worded, and the report repairs that by amending the wording. "Covered by X" is therefore the wrong label. | Verdicts now say whether the letter as worded would be led to the topic; the third test is stated; amendments go to the owner for veto. Where reviewers found the letter would be led (E for 3.1.13 and 3.1.14, A for 3.1.15, G for 3.1.16, K for 3.1.22) the label stays 'covered'. | partly accepted |
| entries-2-5 | *moderate, internal inconsistency.* Two letters are handed the same ruling. The sentence for K under 3.1.22 says "K owns this" about what human review catches; the sentence for D asks D to say what a reviewed state may claim. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-6 | *moderate, wrong.* The entry merges two people. The specialist, George Bergman, wrote the 84 reviews. The person who read the reviews and counted errors is Leslie Lamport, a computer scientist and not a ring theorist. So the count is a non-specialist's classification of a specialist's reviews. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-7 | *minor, wrong.* That is not the paper's title. The finding itself matches the abstract. The abstract adds a result the entry omits and that bears on who reviews: applied mathematicians judged the argument valid more often than pure mathematicians. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-8 | *moderate, missing from the report.* The stated reason is wrong for at least one current paper, which ranks theorems, not papers. It extracts 1.88 million theorems from 102,000 papers and scores them with a PageRank-style method. It makes the report's narrow absence claim stronger: this ranking too has not been checked against experts. | Set-aside rewritten; the 2025 theorem ranking and the syllabus list now appear in section 5. The link-graph study named in a stage-2 objection is left in that record unlisted. | partly accepted |
| entries-2-9 | *moderate, unsupported.* The coverage claim rests on a paper that is not named and is not in section 5, so it cannot be checked. If "the Mathlib study" is Li2026, the claim about it is false: that paper does not mention AM, Graffiti or HR. The verdict itself survives on other evidence the report does not cite. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-10 | *minor, overstated.* The three figures quoted are the three that sit at chance. The same table shows one stated measure, comprehensibility, at about twice random on all three starting theories. "Mostly" is fair, but the reader is not told a hand-written rule did clearly beat chance. The rest of the finding holds. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-11 | *moderate, internal inconsistency.* The heading and the reasoning disagree. The entry's own text puts the surviving literature in A's handbook and B's proof studies; the only strand it places in G is the one it then rejects. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-12 | *moderate, unsupported.* The whole coverage case rests on one review that is not named and is not in section 5, although the coverage test reads "checked by search". The section 4 sentence then cites an exchange about whether such attributes are quantities. | Pelanek 2017 added as the review; the Michell and Borsboom-Mellenbergh sources, which were in the entry's file but hidden by the draft's layout, are now listed; the first finding marked secondary. | accepted and corrected |
| entries-2-13 | *moderate, population mismatch.* The title promises a strand the entry discards: every finding about knowledge over decades is under "Set aside". More important, the figures do not fit the decision they are attached to. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-2-14 | *minor, other.* The first caveat can be removed: the title is on the first page of the PDF. The second should stay as it is unless someone opens the journal page; I believe the journal is Review of Educational Research, 2023, but that is recall only. | DeLaVina title fixed; Yang's journal left unconfirmed. | accepted and corrected |
| entries-3-1 | *serious, overstated.* The study tested seven judges, not two. The report quotes the second-lowest and the highest. All seven passed at least 38% of the proofs experts had failed, and five of the seven sit between 38% and 46%. The paper's own headline is that even its strongest judge has a 38.0% false-pass rate. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-2 | *moderate, wrong.* The correction went too far. On the binary pass/fail measure the report itself quotes, every one of the seven judges errs towards passing by a wide margin. The withdrawn claim is supported for that measure. It is only on mean scores by subject that the bias runs both ways. | Superseded answer in section 6.2 corrected in place. | accepted and corrected |
| entries-3-3 | *moderate, wrong.* The paper gives a denominator. The report read only the abstract and inferred its absence. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-4 | *moderate, internal inconsistency.* Two clauses do not match the entry. (1) Double grading yields agreement, not an error rate; the entry says so itself ("This is agreement, not accuracy"). False-pass rates need an independent ground truth. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-5 | *moderate, internal inconsistency.* "A question with no owner" is the exact ground on which Q and R were added. The entry spreads its strands over K, E, M, H, B and G, and "how the library is made and trusted" is one of the five things the inclusion test names. The report does not say why this ownerless question gets a sentence while R gets a ticket. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-6 | *serious, unsupported.* The sentence rests on nothing the entry holds. All three findings concern Geluk method and debate, which the challenger set aside as not the reason to study these traditions. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-7 | *moderate, population mismatch.* The entry contradicts this. Its own second finding says the Geluk course "ends in examinations and degrees" and that "dissent is punished". A public fixed cycle with marked completions is itself a social reward and a streak. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-8 | *minor, should have been added.* The I sentence asks about a study partner, and the entry's stated decision is "whether the platform offers a study partner". That is R's question. R's sentence is not sent to I, and neither entry refers to the other. | I added to R's fallback list; a second-wave case study added to section 7. | accepted and corrected |
| entries-3-9 | *serious, internal inconsistency.* The outcome is defensible but the reason given is false. (1) Two of the six sentences are about exercise forms, not learner models: 3.1.19 opens "Under exercise forms that need no judging", and 3.1.20 is about scrambled-line tasks "used as practice for writing". The entries themselves call this "G's own critical design question". | G paragraph rewritten; the two exercise sentences routed to the design question on exercises with a copy to G. | accepted and corrected |
| entries-3-10 | *moderate, unsupported.* The entry's own text undercuts the word "covered". It says a G report "built around learner models could miss the topic". Under the ticket's test, a topic the letter's report would probably pass over is not covered; it is repaired by a sentence. | Verdict changed; Ruiz-Primo 1997 added. The two learner-model surveys are not named in the working files, so the verdict now rests on the refutation pass's own search. | partly accepted |
| entries-3-11 | *moderate, overstated.* Overstated. The entry says only that the answer "could change" whether H17's record "can rest on direct link-level evidence, or must fall back to records kept per unit". H17 could also be recorded from ordinary work on tasks that need two units together, with no elicitation at all. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-12 | *moderate, internal inconsistency.* The entry lists response time as an open decision. The sentence rules on it before the report is written. No finding in the entry supports "never". The method's own developers track speed as part of the method, so a brief that forbids the question in advance will not get the evidence reported. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-13 | *moderate, unsupported.* Three loose ends. (1) The claim about A's standard reviews has no source, and the coverage test is marked not checked. My one check points the other way, weakly. | Entry now says A's coverage was not confirmed; sentence names the leads with their reading labels; the K promise dropped. | accepted and corrected |
| entries-3-14 | *minor, overstated.* The finding is fair on its weaknesses but leaves out the study's main strength and the paper's retention data. The control group practised the very task that was tested, for a comparable time, and still gained less. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-15 | *moderate, unsupported.* None of these has a source in section 5, whose table for 3.1.20 holds four computing-education papers only. "The only trials" is an absolute that an unchecked coverage test cannot carry. The case for adding the field fails: it is a venue gap, and discrete-mathematics proof courses fall under B's wording. | STACK page added; WeBWorK dropped; 'the only trials we found'; the large-sample claim marked unresolved. | accepted and corrected |
| entries-3-16 | *minor, population mismatch.* The one study behind this clause is of graded students working for marks in a software course, with no measure of learning. Heavy use of a checker by students chasing a grade may say little about adults who study for understanding with no score. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-17 | *minor, missing from the report.* Correct as far as it goes, but it omits the two facts most relevant to what "machine-checked" may claim. Three of the 16 bugs were in the verification tools themselves, with the stated impact "Verify incorrect programs" for two of them. And the authors found no bugs in the verified protocol code. | Accepted; corrected as the reviewer suggested. | accepted and corrected |
| entries-3-18 | *minor, internal inconsistency.* Four of the five entries in my part say the coverage test was not run and still give medium confidence, without saying what the confidence is in. And the note on status labels promised for A or H does not exist: it is in neither the section 4 table nor section 3.2. | Accepted; corrected as the reviewer suggested. | accepted and corrected |

### 6.2 Objections raised in stage 2 against each candidate

Before the draft, a second agent tried to show each candidate wrong, overstated or already covered. The two most serious objections for each are given here, with the answers the entry writer gave. The entries in section 3.1 state the findings in the challenger's form.

**3.1.1 Learning from connected text versus small units read in a chosen order**

| Objection | Answer | Outcome |
|---|---|---|
| The claim that knowledgeable readers learn more from sparse text rests on about 7 children per cell, aged 10 to 15, reading a school encyclopedia text twice in one session. That is far from a knowledgeable adult reading proofs. | The finding now states the population and cell size, and keeps only the low-knowledge benefit as a direction. | accepted and corrected |
| The dossier framed the adult evidence as an open dispute and missed a 2009 article. With it, both adult studies show skilled knowledgeable readers gaining from cohesion. | The finding now reports both adult studies with their effect sizes and limits, and the brief sentence no longer calls this a dispute. | accepted and corrected |

**3.1.2 Instructional design: cutting a complex skill into separately taught pieces**

| Objection | Answer | Outcome |
|---|---|---|
| The part of the cluster with data already sits in letter A's standard literature. The cognitive load theory's own 20-year review and two handbooks cover the four-component model, and the part-task pooling frames itself in that theory. | The report proposes no new field. It adds one sentence to A's brief that names the literature and the two questions A must answer. | accepted and corrected |
| The four-component pooling was graded as a controlled study. It has no randomised study, pools single-group studies with comparisons, and two of its twelve studies, including the largest effect, are by its own authors. | The finding is now graded as observation about whole programmes and carries these limits. | accepted and corrected |

**3.1.3 Analogical transfer and learning by comparing cases, methods or proofs**

| Objection | Answer | Outcome |
|---|---|---|
| The pooled meta-analysis figure of d = 0.50 overstates the effect for the decision at hand. Against sequential study of the same cases it is d = .37, and in mathematics d = .23. The claim that delay shrinks the benefit is also conditional: the source reports no effect of delay when the principle is given after the comparison. | The finding now reports the sequential-study and mathematics figures beside the pooled ones, with the authors' warning about confounding. The claim about delay is dropped, and the brief sentence asks A to report these figures separately. | accepted and corrected |
| The 48% against 19% result was called direct support for presenting pairs. The selection is favourable: in the one experiment with a behavioural measure the gap was 14 of 20 pairs against 11 of 20 with no direct test, part of the transfer was prompted, and the cases were short with same-session testing. | The numbers stand but the finding is now framed as a laboratory demonstration that motivates a prototype test, with its limits stated. | accepted and corrected |

**3.1.4 Adults who direct their own long study, and learner control of study**

| Objection | Answer | Outcome |
|---|---|---|
| Tough measured how often adults plan their own learning, not whether it works. The dossier used it to say free choice fits how adults learn, and called figures settled that rest on two page images and an unseen sample size. | The finding is now description only. It carries the sample of 66 and the 864 hours as a secondary account, and marks the 700 hours as unreconciled. | accepted and corrected |
| Brookfield's 25 chosen successes, known from an abstract, cannot carry a decision. When to ship an off-platform peer-finding feature is release timing, not one of the things the inclusion test names. | The finding is kept as a hypothesis only, and the peer-finding decision is removed from the entry. | accepted and corrected |

**3.1.5 Retention of studied knowledge over years and decades of disuse**

| Objection | Answer | Outcome |
|---|---|---|
| This is not a missing field. It sits inside letter A one citation step from the technique reviews; what is missing is emphasis, since A's best-known review cites Bahrick only for spacing. | The report proposes one sentence for A's brief and no new field. | accepted and corrected |
| The dossier read the weak grade effect as showing that first-time mastery says little about later retention. The authors and two other sources conclude the opposite: original learning is a consistent predictor of how much survives. | The finding now says depth of original learning is the best-supported predictor, and the small figure reflects a single course grade. | accepted and corrected |

**3.1.6 Second-language acquisition, and the language of proof**

| Objection | Answer | Outcome |
|---|---|---|
| The draft verdict broke the rule. It said extensive reading, word coverage and the four strands failed a criterion, yet carried them into a sentence for A 'as leads to test'. | Those three items are dropped from the brief sentence. They fail for want of real findings for this audience, not for want of a nameable decision. | accepted and corrected |
| A is the wrong home. Everything with direct evidence on mathematical text is in B's journals, and the A-bound items are one artificial-language study that A's own theory predicts and a contested feedback contrast. | The home letter is now B and no sentence goes to A. | accepted and corrected |

**3.1.7 Being stuck on a proof, and setting a problem aside to return later**

| Objection | Answer | Outcome |
|---|---|---|
| The dossier said the direction was usable: work to a real impasse, then fill the gap with lighter work. The nearest controlled test on a mathematical task, which the dossier missed, found no such effect, and the meta-analysis's authors state the lighter-work result for word puzzles only. | The advice is withdrawn. The entry now reports the two-study null, with its limits: a 2.5-minute break, an unpublished dissertation, abstract only. | accepted and corrected |
| Calling the meta-analysis evidence of a real benefit is too firm. The effects vary as much as they average, the bias check is a single regression, and the tasks are minute-long puzzles. | The figures stand, since both readers confirmed them in the paper. They are now reported as numbers about short laboratory puzzles with large variation, not as support for a benefit on proofs. | accepted and corrected |

**3.1.8 Didactic transposition and praxeologies: what rewriting does to mathematics**

| Objection | Answer | Outcome |
|---|---|---|
| The case that B already covers the field rested on where the papers were published, not on reading B's surveys. Read directly, the standard survey names the tradition but says nothing on content selection or lost questions. | The report now rests on the survey as read, and the sentence for B's brief names the two questions outright. | accepted and corrected |
| Calling the model a rival to the present unit kinds is overstated. Techniques are already first-class units, and the point that a proof should also explain belongs to letter D. | The finding now claims only two additions, task type and technique scope, and is graded as description with no evidence of benefit. | accepted and corrected |

**3.1.9 How much experts leave out when they describe their own methods**

| Objection | Answer | Outcome |
|---|---|---|
| The dossier admits a report on C would not reach this literature, which points to adding a field. It then says B, G and F reach it, on search snippets nobody opened. | The report no longer claims B or G cover the topic. It says coverage is unverified and that, under the strict bar, the doubt resolves to one sentence in C. | accepted and corrected |
| The whole case for a separate report fails on population. Every trial is trainees learning a multi-step job procedure; the one study near the audience shows a small effect. | The case for a whole report is dropped. The findings now state that the evidence is procedural and that the nearest-audience effect is small. | accepted and corrected |

**3.1.10 History of mathematics as a guide to teaching order and selection**

| Objection | Answer | Outcome |
|---|---|---|
| The dossier's rescope asked whether the inherited university canon was selected for purposes other than understanding. That claim is our inference, every source behind it was unreadable, and H11 does not propose frequency across programmes as importance. | The canon clause is dropped from the sentence for C. It may return as a follow-up question if a later report finds evidence. | accepted and corrected |
| Calling the German study 'the one controlled comparison' and 'the only positive result' is contradicted by the dossier's own source, which names five effectiveness studies, one on college students. | The finding now reads 'the one comparison we read', and the five unopened studies are stated. | accepted and corrected |

**3.1.11 Theory met as problem sheets and defended in one-to-one conversation**

| Objection | Answer | Outcome |
|---|---|---|
| The dossier read the critics one-sidedly. It reported their eight drawbacks of the sheets but not the seven advantages printed just above, nor their statement that sheets support self-teaching and distance study, and it merged their whole-class dialogue with the one-to-one acceptance talk. | The findings now give both lists, keep the two kinds of dialogue apart, and no longer say that a platform without live conversation resembles the weakened form. | accepted and corrected |
| The field name assumes the system delivered theory. A memoir the dossier had not read says the original classes covered very little in three years and gave pupils an illusion of discovery. The later course was more ambitious, so coverage is contested. | Coverage is now reported as contested between sources, the illusion-of-discovery cost is added, and the brief sentence asks how much material was covered. | accepted and corrected |

**3.1.12 How mathematical results are certified and passed on between people**

| Objection | Answer | Outcome |
|---|---|---|
| The main study places itself in the literature of D and of mathematics education: its predecessors are in philosophy and education venues. A D author told to look would find it, so a new field is not warranted. | The report recommends one added sentence for D and no new field. The limit is stated: this rests on one source's own account and reference list, not on a check of D's handbooks. | accepted and corrected |
| The dossier drew design conclusions across a gap the source itself marks. The evidence is about new research papers; the platform's units are established material, and learners working through a unit are not researchers who build on a result. | The finding is now limited to research-paper refereeing, the transfer is labelled as our own inference, and the claim that learner use builds trust is dropped. The decision is narrowed to units that cannot be machine-checked. | accepted and corrected |

**3.1.13 Network science of mathematical knowledge: computing importance or prerequisites from a graph**

| Objection | Answer | Outcome |
|---|---|---|
| The only strong strand sits inside E. The core paper names work on the Isabelle and Mizar libraries as its predecessors, and E's literature already holds an evaluated use of PageRank on proof graphs that the dossier missed. | The entry is a one-sentence addition to E's brief, not a new field, and the PageRank evaluation is now a finding. | accepted and corrected |
| The claim that nothing tests a network-derived quantity against an outside reference was too broad. PageRank has been scored against prover success, and link-graph prerequisite relations against course listings. | The absence is now stated narrowly: no test of theorem importance against mathematicians' judgement, and none of traversal order in mathematics with learners. | accepted and corrected |

**3.1.14 Programs that make definitions and conjectures and score their interest**

| Objection | Answer | Outcome |
|---|---|---|
| A report on E would reach this work anyway. E's standard position paper has a section on conjecturing and computed interest, and the papers it leads to summarise AM, Graffiti and HR. | The entry is now a sentence for E's brief, not a new field. The sentence asks E to go deep enough on the older systems, which it might otherwise skip. | accepted and corrected |
| Graffiti's record is credited to the wrong thing. The first 746 conjectures predate the Dalmatian rule, and the author chose by hand which to announce. | The finding now credits the record to the program across versions and its author's selection. The brief sentence asks E to settle whether a record belongs to the rule or to the person. | accepted and corrected |

**3.1.15 How accurately learners judge their own understanding, and what self-report is worth**

| Objection | Answer | Outcome |
|---|---|---|
| The stronger strand, accuracy of self-judged understanding, is a named part of A's standard handbooks and has its own review tradition. A report on A reaches it without being told. | The field is not added. It becomes one sentence in G's brief, where the decision about what the profile accepts as evidence sits. | accepted and corrected |
| The dossier said that eliciting honest confidence is in neither A's nor G's reading. That is wrong: learner-declared confidence is a standing topic in open learner models, and honest-reporting scoring rules are decades old in psychometrics. | The claim is withdrawn and the brief sentence now names both literatures. The challenger saw them as search-result text only, so how prominent they are in G's reviews stays unconfirmed. | accepted and corrected |

**3.1.16 Validity theory: what a learner profile is entitled to claim**

| Objection | Answer | Outcome |
|---|---|---|
| The core is already in G's standard literature. The first review a G author would open states the grain trade-off, identifiability, validity against predictive fit and the weakness of per-learner parameters, and evidence-centred design frames assessment as an argument from evidence. | The entry is a one-sentence note for G, not a new field. The clauses on grain, model degeneracy and cross-learner confidence were dropped from the sentence because G will reach them unprompted. | accepted and corrected |
| The proof-comprehension study was read selectively and overstated. The r = .28 was against a 7-item subset with alpha .61; the test correlated r = .55 with course scores; the authors call the result acceptable. "Barely agree" does not hold. | The finding now carries all the figures and the authors' verdict, and the generalisation to the platform's audience is removed. The r = .23 with course scores is kept, since it leaves open that the two instruments measure different things. | accepted and corrected |

**3.1.17 Task sampling: how many varied observations a claim needs (generalizability theory, with health-professions assessment as an instance)**

| Objection | Answer | Outcome |
|---|---|---|
| The field's central result is already in G's measurement literature, on mathematics tasks, and self-assessment and retention are in A's. A full report would mostly restate an untested transfer from examined clinical trainees to adults proving theorems. | The field is not added. G's brief gets one sentence, rewritten to name occasions as well as tasks and to drop self-assessment, which is A's. | accepted and corrected |
| The mathematics sample is 105 sixth-grade pupils doing hands-on tasks on one occasion, scored by people. Nothing links it to adults writing proofs, so the figure of 15 tasks cannot be carried over. | The finding now states the sample, says the task effect is mixed with occasion, and lists the size of the effect for proof tasks as unknown. | accepted and corrected |

**3.1.18 Direct measurement of the connections a learner holds between ideas**

| Objection | Answer | Outcome |
|---|---|---|
| The laboratory result was overstated. The unit was a set of two or three links, not a single link, and the claim of specificity rests on one test being significant and its partner not, with four uncorrected tests and overlapping problem types. | The finding now reports only the positive half, with its numbers, the toy domain and the 15 minutes of study. It is called a weak lead. | accepted and corrected |
| Relatedness ratings measure quick association, not the connection in H1 and H17. Learners give first impressions in 10 to 15 seconds and are told no rating is right or wrong, so a rating cannot tell 'used in the proof' from 'the words occur together'. | The brief sentence now leads with concept-map scoring, where links are labelled, and asks whether a measure captures a stated reason or only association. | accepted and corrected |

**3.1.19 Perceptual learning: classification and matching trials that train seeing mathematical structure**

| Objection | Answer | Outcome |
|---|---|---|
| No platform decision belongs to this field alone. The new exercise form is G's critical design question, response time is G's learner-model question, and formula layout is K's. | The report does not add a field. It adds one sentence to the brief of the design question on exercises, with a copy to G. (The draft's promise of a clause for K on formula spacing was dropped in the refutation pass.) | accepted and corrected |
| The dossier said the one randomised undergraduate trial found no gain for proficient students. Those students trained for 17.8 minutes on a middle-school module, improved from pretest to posttest, and sat in cells of 14 and 11 with no test of the difference between the two halves. | The finding now gives the figures and says this is not a shown null. The claim is removed from the brief sentence. | accepted and corrected |

**3.1.20 Computing-education research on learning against an automatic checker**

| Objection | Answer | Outcome |
|---|---|---|
| An existing letter already covers each strand. The scrambled-proof form is in mathematics assessment tools, checker behaviour is in the feedback and tutoring-system literature with learning measured, and the proof-assistant work has no computing-education sources at all. | The report does not propose a new field. It adds one sentence to G's brief that points at the computing venues and tells G to set those papers beside the tutoring-system work. | accepted and corrected |
| The autograder study was said to compare a penalty against unlimited checking. In fact the earlier term had a 12-hour wait, and the wait, a coverage grade, self-run tests and a forgiveness rule all changed together. The dossier also gave only the median grade and missed the 10-point fall in the average. | The finding is cut down to what the study shows: submissions halved and a third reported more self-testing when the rules changed, with the average grade and the confounds stated. The second study, known only from an abstract, is dropped. | accepted and corrected |

**3.1.21 Long-lived religious and scholastic traditions of intensive daily text study**

| Objection | Answer | Outcome |
|---|---|---|
| The dossier chose N as the home and gave it a sentence with four tasks. N's literature already reaches paired study, shows nothing on disputation or commentary, and holds none of the evidence on memorising, oral assessment or library shape. | The home is moved to I and the sentence is cut to persistence only, the one strand where description of communities is the right kind of evidence. The challenger's confidence in I over N is low. | accepted and corrected |
| The dossier said no study compares these methods with solitary study. That overstates it: controlled comparisons of paired-study teaching exist, a Korean meta-analysis is cited, and there is empirical work on monastic debate. | The finding now says only that no study seen measures understanding, and it reports the one trial opened with its numbers. The meta-analysis and the debate studies were seen as search snippets only and are not relied on. | accepted and corrected |

**3.1.22 What each check on machine-written mathematics actually catches**

| Objection | Answer | Outcome |
|---|---|---|
| The dossier said it found no study of people reviewing machine-written proofs. Two large studies have experts grading such proofs, both with double grading. | The report now cites both studies and keeps only the narrower gap: nobody has measured a reviewer's miss rate against an independent ground truth on mostly-correct material. | accepted and corrected |
| "Neither expert readers nor AI judges give one reliable verdict" is overstated for people and under-described for AI. Mean score inflation hides false-pass rates that vary enormously by model. | The human claim is cut to 'standards differ at the margin' beside the 90.4% agreement figure. The AI claim now gives the range of false-pass rates. (Corrected again in the refutation pass: on pass or fail all seven judges false-passed far more often than they false-failed; only on mean scores by subject did the bias run both ways.) | accepted and corrected |

## 7. Method and coverage

**Agents.** Multi-agent workflow mode ("ultracode") was on, and every stage ran as a workflow; no stage used ordinary subagents. No workflow launch waited for approval. About 95 agents ran in five workflows.

1. **Sweep (14 agents).** Fourteen scouts, each with one lens and blind to the rest: the five parts of the inclusion test (taught, units, practised, measured, made and trusted); hypotheses H1 to H12; hypotheses H13 to H24; the two fixed points; professions; language, text and knowledge; mind and brain; computing; a contrarian lens; and traditions outside the English-speaking university. They returned 109 candidates.
2. **Deep read and challenge (44 agents).** The candidates were grouped by hand into 22 clusters and 22 leftovers. For each cluster one agent merged the scouts' work and re-opened the main sources, and a second, independent agent attacked the result.
3. **Entries and new tests (25 agents).** One agent per cluster wrote the entry from the dossier and the challenge. One agent assembled Q from four clusters. R had never been tested as a whole, so it was given its own dossier and its own challenger.
4. **Refutation pass (9 agents, 3 of them run twice).** See section 6.1. Three reviewers (provisional rejections, source audit, completeness) were stopped by a model usage limit on the first run and were started again.

**The bar, and its effect.** In stage 2 both agents were told to add a field only if a competent report on the nearest letter "would probably not reach it", and to choose the stricter verdict when unsure. All 22 clusters came back "not a new field". That agreement partly reflects the instruction: "reachable from a handbook of A" is weaker than "A's report will answer it". The refutation pass used the ticket's own test, and the verdicts in section 3.1 were rewritten to say which part of the test each candidate fails. Our third test, enough for a report of its own, is stated as ours.

**Search refusals.** In stage 2 a shared limit on web searches ran out, and 14 of the 22 challengers had some or all of their searches refused. The refutation pass ran with searches working and checked 13 of those 14 coverage judgments, mostly at snippet level. One (3.1.3) was never checked by search.

**Reading.** The fetch tool returns a model's account of a page, not the page. Raw text was seen only where a PDF could be saved and extracted, or a page pulled directly. Many publishers and several archives blocked both. Section 5 marks each source accordingly.

**What was left out.**

- Field L, the owner's own experience, which a separate interview covers.
- Anything that bears only on the application stack, sync, an MCP server, a cross-platform standard, sibling platforms, funding, governance or law. The line we drew: how the content is made and trusted is in scope; who runs the project is not.
- Sources not in English, except three Russian texts on the Moscow problem sheets. The French, German, Russian, Chinese and Japanese literatures on teaching mathematics were reached only through English summaries.
- Books. Almost every source is a paper, an abstract or a web page.
- The 22 leftover candidates of section 3.2, which had no deep read.

**Follow-ups we would propose.**

1. Open the flagged sources in section 5. Those that matter most: the 2011 review of human and computer tutoring (R), the 2007 review of hypertext reading (Q), Bahrick and Hall (1991) on lifetime retention of school mathematics, and Inglis and Alcock (2012) on how mathematicians read proofs.
2. Look for any study of adults who teach themselves advanced mathematics. We found none. If none exists, say so in "The fundamental approach" and treat the audience as a prototype question.
3. Give the leftover candidates in section 3.2 that rest on recall alone one proper search each.
4. For the second wave: a teardown of the Moscow problem-sheet course under F, and a case study of one long-lived study community as the nearest precedent for the fixed audience.
