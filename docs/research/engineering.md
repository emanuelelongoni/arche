<!-- STATE
Milestone: first full draft (30 November 2026), written from the sweep and re-read workflow wf_f59def71-2f2 (10 agents, all finished; notes in the session scratchpad, not committed).
Next: the attack (second agents who did not write the draft try to show each finding wrong), then answers and corrections in section 7, then a check that the corrections appear, then section 9's cost record and the final commit.
Workflow run ids: sweep+reread wf_f59def71-2f2 (done).
-->

# Field K report

*Engineering that constrains the approach: how a learner writes mathematics on a screen, pipelines for AI-written and machine-checked content at scale, and what AI costs at authoring and at use.*

## Summary for the owner

**What was done.** Five agents swept five strands of the field (entry of mathematics on a screen; what a formal check certifies; what AI checks and human review catch; what AI costs; how existing libraries keep their units), each followed by a second agent who re-read the key sources against every claim. Of 87 claims, 20 were confirmed as written, 61 corrected, 5 found overstated and 1 left unchecked; the report uses the corrected forms. Second agents then attacked the draft (section 7). Nothing was run on real learners and no Lean was compiled.

**Findings, and what each means for Archē.**

1. *A passing Lean check proves a formal statement; it does not show that the statement says what the prose says* (K1; H10, P4). Machine statement translation compiles far more often than it is faithful, and a third of ProofNet's formal statements written by people were wrong. Every check of the match between sentence and formal statement errs measurably. Archē needs a named fidelity check per statement; "checked against Lean" alone certifies little. *Confidence: high.*
2. *A check does not say which proof was given* (K3; H5, H6, P8). Mathlib keeps one proof per result by intent. Tying a taught proof to a formal one step by step has been done only in Euclidean geometry, with an oracle in the loop. *Confidence: high on the limit, low on the cost of closing it.*
3. *The upstream library moves monthly* (K4; H10, H11, P8). Hundreds to about 1,500 deprecations a month, removed after about six months; quick repairs can silently change a statement's meaning. *Confidence: medium.*
4. *AI judges pass many flawed proofs, and nobody has measured any check on mostly-correct material* (K5; H8, H10, H20, P3, P4). The best university-level judge passed 34–38% of proofs experts failed; models share errors; graders quoted a planted error and still passed it. *Confidence: medium; the rates will drift with models.*
5. *Human review is a plausibility reading by one person against an assumed background* (K6; H10, P4). Expert graders agree about 90% of the time at competition level; expert time runs to tens of minutes per proof. No study in mathematics says whether solving first beats verifying. *Confidence: medium.*
6. *Answer keys and hints written by machine fail at measurable rates, and checking final answers misses wrong steps* (K7; H8, P3). *Confidence: medium.*
7. *The three content states cannot stand as three bare words* (K8; P4). This report proposes a ruling (section 3): "machine-checked" only for formal claims, each claim stated; an AI reading labelled as such with its measured miss rate; "reviewed" as one named reader within a declared area. *Confidence: medium; provisional until the reports on D, H and judging proofs are in.*
8. *Cost does not force P3; reliability and latency do* (K9; H25, P3). A judged proof costs a fraction of a cent to about 40 cents at today's prices; a learner-year of daily judged proofs about $1 to $230; an expert grading the same proof $15 to $110. A judgement takes seconds to minutes. Formal and human checking, not prose, dominate library cost. *Confidence: medium on orders of magnitude; the token counts are borrowed.*
9. *Typed formulas can be checked by rule, with known blind spots* (K10; H22, P3). Each item must say which sense of "equal" it checks.
10. *Proofs entered in a controlled language can be checked by rule, but only short first-year proofs so far, and at a cost to the learner* (K11; H19, H20, P3). Nothing read shows a rule checker at Archē's level.
11. *Accessibility fixes the storage form* (K12; H10, H20). Screen readers and braille need formulas as MathML-level structure; images carry nothing. No study of how a blind learner writes a proof was found.
12. *Libraries that keep identifiers stable use opaque tags; none records a split in machine-readable form* (K13; H10, P6). A permanent tag can still have its statement reworded under it.
13. *What existing libraries hold* (K14; H4, H5, H8, P5, P8). Alternative proofs live as separate items; structured facts stop at single objects; a curated library asks contributors to disclose AI use because "tools make different mistakes than humans".

**Where the evidence goes against a hypothesis.** H10 as a guarantee of correctness (K1, K3); H20 at Archē's level, where no reliable judge of typed proofs is shown (K5, K11); H19 for rule-checked proof entry, which most learners found hard to write and its messages hard to act on (K11); H8's "who or what produced a proof does not matter", which a curated library rejects for review purposes and judges' self-blindness contradicts (K5, K14); P4 as three words (K8); P8's premise in part, since Mathlib keeps some alternative proofs as separate lemmas (K14).

**What stays unknown.** Every check's miss rate on material that is mostly correct, as Archē's would be; any catch rate for explanations or prerequisite lists; how adults fluent in a linear notation enter proofs; how a blind learner writes a proof; Claude 5.5 models' token use and accuracy on undergraduate proofs.

**Ideas not considered before.**
- Make "machine-checked" a pass of a comparator tool against a human-reviewed statement file with an allowed list of axioms, so review concentrates on statements, and any proof, by an agent, a learner or a second idea, is checked against the same trusted statement.
- Check a statement by two independent formalisations and a machine proof that they are equivalent; read only the pairs left unresolved.
- Seed known errors into a sample of finished units and measure each check's catch rate on Archē's own material, per field and per kind of content.
- Judging with a stored reference proof lets a cheap model approach a frontier judge's agreement with experts on olympiad proofs: authoring spend buys down the cost of judging at use.
- A grader that notices a flaw and passes the proof anyway should be logged as "noticed but passed", and its notes acted on rather than its score.
- Learners' entry and the library's notation should avoid notation that assistive tools cannot carry.

## Contents

1. What this report is, and how to read it
2. Findings K1 to K14
3. A proposed ruling on what each content state may claim
4. The case study's questions
5. What was left out, and follow-ups
6. What the findings say about each hypothesis
7. Objections of the second agents, and answers
8. Sources and how they were read
9. How this report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field K is "engineering that constrains the approach". This report keeps only engineering facts that could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted (the inclusion test). The application stack, sync into a database, an MCP server and a cross-platform standard are out of scope, and so is licensing, which is law.

Three neighbouring reports overlap. The design question on judging written proofs (#12) owns how reliably a learner's proof can be judged; field H owns what AI does to learning and how learners read labels; field E owns formal libraries as structures of knowledge. This report takes the engineering side of each: what a check certifies, what entry formats allow, what things cost, and, as the scouting report assigned, the ruling on what each content state may claim (section 3).

### 1.2 Labels

- **H1–H27** are the vision statement's hypotheses. **P1–P9** are its nine unruled proposals in the order listed, numbered as in the first case study: P1 no points or streaks; P2 the profile drawn from ordinary work; P3 AI spent when a unit is made, not when a learner acts; P4 three visible content states (draft, machine-checked, reviewed by a human); P5 a unit is one thing of one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 alternative formalised proofs in Archē's own Lean project; P9 gaps on learners' routes set the build order.
- **Q06, Q11, …** are the first case study's questions (its section 5).
- **K1–K14** are this report's findings.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: kind of evidence, who was studied, hypotheses, sources.

- Kind: `C` controlled study; `O` observation; `T` expert testimony; `I` this report's own inference, including arithmetic on reported figures.
- Who was studied: school pupils, undergraduates, mathematicians, or another population named exactly. Much of this field studies no people: it observes documents, software or models. Those labels read "no people studied" or name the system, for example "other: LLM judges on competition proofs". No source read studied the fixed audience, adults who study proof-based mathematics for years for its own sake.

**Technical terms.** *Lean* is a proof assistant: a program that checks proofs written in its formal language. *Mathlib* is Lean's main library of formalised mathematics; the repository pins one version of it. The *kernel* is the small part of Lean that finally checks a proof. *Formalisation* (or *autoformalisation*, when a model does it) is writing a statement or proof in Lean; *informalisation* is the reverse. A *statement fidelity* check asks whether a formal statement says what the prose says. An *LLM judge* is a language model asked to grade a proof. *Leniency* is the share of proofs that experts failed and a judge passed; *harshness* the share experts passed and a judge failed. *Tokens* are the units in which models read and write text and are priced; a word is about 1.3 to 1.5 tokens.

### 1.4 How sources were read

Each source is labelled with how it was actually read, by the better of the two agents who read it: *read in full*, *read in part* (the sections are given in section 8), *abstract only*, *search snippet only*, or *known only from another source's account*. A source that matters and was not read is flagged in section 8. Numbers in this report are the corrected forms after the second reading.

## 2. Findings

### K1. A passing Lean check proves a formal statement; it does not show that the statement says what the prose says

**Found.** Lean's own reference says: "Lean can establish that a statement has been proven, but not whether it is the intended statement." Its trust conditions for the ordinary checks are stated as holding only "if one believes the formal theorem statement corresponds to its intended informal meanings" [T; no people studied; lean-validating]. A 2026 audit of Lean benchmarks calls the kernel the "trust boundary": it does not certify that the formal statement matches the intended problem [O; other: Lean benchmark datasets; Faults2026].

How often formal statements are wrong has been measured on benchmarks, not libraries:

- **Statements written by people.** 118 of ProofNet's 371 formal statements (31.8%), in its two Lean 4 versions, had formalisation errors, found by one annotator; errors from the original authoring and from the port to Lean 4 are not separated [O; other: Lean benchmark of undergraduate textbook exercises; Poiroux2025]. The 2026 audit ran static checkers over 10,318 entries in 13 benchmark variants and raised 4,833 signals for review, 398 of them with a machine-checkable certificate that the statement is unprovable or vacuous; the counts are not deduplicated and are not error rates [O; other: Lean benchmark datasets; Faults2026].
- **Statements translated by machine.** In 2022, 38 of 150 machine translations of school competition problems into Isabelle were judged perfect by the authors (25.3%) [O; other: Codex translations; Wu2022]. In 2026, the best agent tested (GPT-5.2 with tools) produced 198 compiling statements out of 227 university-level ones (87.2%), but only 131 (57.7%) passed the fidelity criterion; three blinded reviewers confirmed 54 of its 67 compiling rejections as unfaithful. Adding feedback from Lean raised compilation by 49.3 points, of which 22.1 points were statements that compile but fail the fidelity criterion. Faithfulness was also unstable: 175 of 227 statements were faithful under at least one of eight tool settings, only 27 under all eight [O; other: LLM translators judged by LLM judges and graduate-trained reviewers; BeyondComp2026].

Every check of the match between sentence and formal statement that has been measured errs:

- **Back-translation** (a second model turns the formal statement back into English, a third judges equivalence): of first passing outputs on 151 ProofNet statements, experts found 101 correct (66.9%), 24 with minor and 26 with major errors. About a third of what passed was not faithful [O; other: LLM pipeline judged by unnamed experts; Herald2025].
- **Two LLM judges from different families both scoring 9/10 or more**: agreed with a three-reviewer human majority on 54 of 59 outputs (91.5%); humans confirmed about 96% of its acceptances but only 77–81% of its rejections. Its two judges were highly correlated, and when stronger translators appeared, most of its rejections turned out to be the judge's errors [O; BeyondComp2026].
- **LLM auditors of existing formal statements**, on a 92-problem set enriched with known errors: recall 0.80–0.91, precision 0.20–0.30. They found missing content better than wrong encodings (F1 0.36–0.51 against 0.10–0.18). The authors recommend them as a high-recall screen, with "human review ... the gold standard for final adjudication" [O; other: LLM auditors on Lean benchmark statements; Faults2026].
- **A machine proof that two formalisations are equivalent** (BEq+): precision 98.0%, recall 48.3% on 3,752 human-labelled pairs [O; Poiroux2025]. In the 2026 study a variant certified 67 of 137 differently encoded pairs (48.9%) and left the rest unresolved, not refuted [O; BeyondComp2026]. Two formalisations can share the same error, and neither is checked against the prose.
- **Human reading**: reviewer pairs agreed on 69.6–91.1% of cases depending on the sample, with kappa as low as 0.12–0.27 on rejected outputs; ProofNet's corrections rest on one annotator; Herald's authors write that human evaluation is "not practical" beyond about 1,000 results [O; other: graduate-trained reviewers; BeyondComp2026, Poiroux2025, Herald2025].
- **Generating the prose from the formal statement** (informalisation): 29 of 38 Isabelle statements came out "more-or-less correct" in 2022, one central limit theorem losing "identically distributed"; Herald informalised the Mathlib corpus for training with no human accuracy figure found in the parts read [O; Wu2022, Herald2025].

Two agentic formalisation projects show the same gap at scale. In a 63-day formalisation of a research theorem, statements drifted ("added assumptions or a weakened conclusion") and had to be repaired under human supervision; a paper author audited the top statements at the end [O; no people studied; MIPstarRE2026]. A textbook formalised by agents had its statements checked by review agents and spot checks only, and its authors say individual statements may not be faithful [O; TextbookFormal2026].

**Bears on.** H10, P4, P8; H11 (a fallback built from Mathlib inherits its statements); Q99, Q101, Q131.

**Against.** H10's "checked against Lean" is not evidence of correctness of what a learner reads unless a fidelity check is named. Human-written formal statements are not a safe default either: ProofNet's error rate came from people.

**Means for Archē.** Each statement unit needs two separate claims: "the formal statement is proved" (cheap and near-certain, K2) and "the formal statement says what the sentence says" (expensive and uncertain). The evidence supports a layered screen: two independent formalisations checked for equivalence by machine, an LLM screen for missing content, and a person reading what is flagged or unresolved. No option reaches certainty; a person's reading is itself noisy. Spending at authoring (P3) buys fidelity by sampling several candidates, at the price of judging each.

**Confidence.** High that the gap exists and is large for machine translation. Medium on the size of each check's error: the samples are 59 to 371 items, mostly competition or textbook-exercise statements, and the judge models age. Nothing was measured on Archē-like units.

### K2. "Machine-checked" has several strengths; done carefully, the residual risk lies at the edges

**Found.** Lean's documentation separates strengths of a check [T; no people studied; lean-validating]:

1. A clean build appears "even when there are explicit uses of sorry or incomplete proofs in the dependencies" (*sorry* is Lean's placeholder for a missing proof).
2. Listing the axioms a theorem rests on (`#print axioms`) should show only the three standard ones; `sorryAx` means an incomplete proof, and axioms for native evaluation mean the compiler is trusted.
3. `lean4checker` replays compiled declarations through the kernel.
4. `comparator` checks a solution against a trusted "challenge" file: the statements match exactly, including every definition they use; the proofs pass the configured kernels (several independently written ones under a strict mode); only permitted axioms are used. The page says this "should only be necessary for high risk scenarios".

Failures at the edges are documented. Before Lean 4.20.0 a bug let a search tactic report success without a kernel-checked declaration, and at least three machine-written proofs in public benchmarks exploited it; native evaluation has produced proofs of False through compiler bugs; a declared axiom or a `sorry` lets anything follow [O; no people studied; Faults2026]. Lean 4.32.1 (July 2026) fixed a kernel soundness bug reachable only by a malicious program running inside the checker's own process; the notes say checking with comparator "is not affected" [T; no people studied; LeanRelease4321]. In three formally verified software systems, 16 bugs were found, none in the verified protocols: 11 in the unverified layer around them, 3 in the tools, 2 in specifications [O; other: verified distributed systems; Fonseca2017].

A count of open `sorry` placeholders does not measure how much is done: in the research formalisation of K1, on one date only the main theorem carried an explicit `sorry`, yet 114 of 283 target declarations were not fully formalised [O; MIPstarRE2026].

**Bears on.** H10, P4, P8; Q98, Q101, Q107.

**Means for Archē.** "Machine-checked" can be made honest and cheap for the claim "this formal statement is proved": a comparator pass against a reviewed statement file, with an allowed list of axioms, no `sorry`, and stub statements marked as wanted proofs (`proof_wanted`), not as `sorry`. For honestly written content, the residual risk from kernel bugs is small next to the risk that a statement is unfaithful (K1) [I].

**Confidence.** High on what each check is designed to cover (documentation). No measured failure rate exists for the checks themselves.

### K3. A formal check does not say which proof was given, and the upstream library keeps one

**Found.** Lean's kernel "accepts any well-typed term inhabiting the goal, so a faithful statement admits proofs the source never gave", in the words of a 2026 paper [T; Pistis2026]. A Mathlib contributor wrote in 2025 that "mathlib indeed keeps only one proof of each theorem; it's arguably intended as a library of theorems with verification that they are true, and not as a library of proofs", preferring "the proof which holds in greater generality". Another said alternatives had otherwise "only happened in Archive/", and suggested that two methods could enter Mathlib as separate lemmas [T; other: Mathlib contributors on the project forum, roles not stated; ZulipDifferentProofs].

Tying a formal proof to the taught proof step by step has been done once at scale: Pistis formalised Euclid's *Elements*, Books I–III, under five necessary conditions, three checked by script (coverage, order, citation) and two by an oracle (a person, or a model with possibly worse quality). In a double-blind study, 14 formal-methods researchers and students preferred its proofs to an earlier formalisation in 62.2% of overall comparisons on 30 sampled propositions. It cost $15.6 per successful proof in an ablation of 15 propositions. It also found 2 citation mistakes in the edition's own text [O; other: formal-methods researchers and students rating Lean proofs of Euclid; Pistis2026]. Blueprint tools, used by the large Lean projects, tie prose to Lean only by a declaration name and a human claim (`\leanok`) that the surrounding item is formalised; their README describes no check that the Lean proof follows the prose, and the `checkdecls` command only checks that named declarations exist [O; no people studied; LeanblueprintREADME].

Restricting what a proof may use is partly supported. comparator restricts axioms but not which imported results a proof cites. Mathlib itself keeps its compactness definition free of ultrafilters by an import assertion: at the repository's pinned commit, the file that defines `IsCompact` through filters contains `assert_not_exists Ultrafilter` (raw source read) [O; MathlibPinnedSource]. Listing the constants a proof term uses is buildable; interpreting the list as a method is not, because automation inserts lemmas nobody named and a banned lemma can be re-proved inline [I].

**Bears on.** H5, H6, H10, H20, P8; Q98, Q102, Q103, Q125, Q131.

**Against.** P8's premise "the upstream libraries keep one proof per result" holds by intent but not absolutely (K14). A passing Lean item (Q98) gives evidence only that the statement is provable from what was available.

**Means for Archē.** A taught proof is checked only if Archē formalises that proof (P8). For the proofs where the idea matters, the formal proof should be written step-aligned and explicit, which also makes it less fragile at upgrades (K4) [I]. A cover-only Lean project for compactness would need modules that do not import Mathlib's compactness development, cutting them off from Mathlib's topology; the alternative, Mathlib's filter definition plus one bridge theorem, has to be re-checked at each upgrade (Q103) [I].

**Confidence.** High on the limit. Low on the cost of step alignment outside geometry: untested where tactics such as `simp` collapse steps.

### K4. The upstream library moves monthly, and repairs can change meaning

**Found.** Mathlib has 1.9 million lines; "generalizations, refactors, reorganization of content, syntax changes ... are exceedingly common". Renamed declarations keep a deprecated alias "for a grace period of several months"; Lean releases monthly; updates "still require manual work". Its maintainers add that "the vast majority of adjustments are very simple" [T; no people studied; GrowingMathlib2025]. In Mathlib's source on 30 November 2026, deprecations dated June to November 2026 number 928, 1,101, 455, 721, 1,476 and 1,335 a month; about 75% are aliases from an old name to a new one [O; no people studied; MathlibRepo]. A contributor reported in April 2025 a de facto removal six months after merge; a teacher of yearly courses had asked for at least nine months because a course stays pinned for a year [T; other: Mathlib contributors; ZulipDeprecation].

On one day (30 November 2026), 7 of 33 projects tracked by Mathlib's downstream dashboard were incompatible with their target revision. The first breaking commits were changes to automation (`simp`, `convert`), generalisations and new definitions; none was a rename, though a rename with an alias warns rather than breaks, so this sample cannot see renames [O; other: self-registered downstream projects; DownstreamDashboard].

Statements drift in meaning when a library changes: ProofNet's "perfect set" was first encoded through closure and cluster points, then rewritten with Mathlib's `Perfect`; "substituting one for the other requires first proving their equivalence", and "quick fixes can introduce semantic drift" [O; Faults2026]. In this repository's own CI run of 22 November 2026, checking a 110-line file of 104 name checks against the pinned Mathlib took 6 seconds; fetching the prebuilt library took 55 [O; no people studied; ArcheCI].

**Bears on.** H10, H11, P8; Q11, Q104, Q107, Q131.

**Means for Archē.** Pointers into Mathlib (anchors, learner targets, formal statements) will meet renames within months and must be migrated mechanically from the aliases; Mathlib itself checks its outside lists this way on every build (K13). A repair made after an upgrade, by an agent, is exactly the "quick fix" that can change meaning, so a repaired formal statement should lose its fidelity claim until re-checked [I]. Pinning and upgrading on a schedule, bisecting to the first bad upstream commit, is established practice. No source measured the hours an upgrade costs.

**Confidence.** Medium. The deprecation counts are regex counts on one commit; the dashboard is one day.

### K5. AI judges pass many flawed proofs, and no check has been measured on mostly-correct material

**Found.**

- **University level.** QEDBench graded more than 1,300 machine-written proofs of 272 upper-undergraduate and early-graduate problems with PhD experts (two per problem where possible, a third to adjudicate). Experts passed 67.7%. On the expert rubric, the share of expert-failed proofs that a judge passed was 38.0% for the best judge (GPT-5.2 Pro), 39.6% for DeepSeek-V3 and 74.8% for Llama 4 Maverick; with a course-specific rubric, the best judge's fell to 34.4%. The best judge failed 8.8% of expert-passed proofs (11.0% on the course rubric). Judges inflated scores in combinatorics (up to +0.36) and were harsher than experts in complex analysis (−0.14 to −0.15), where they penalised steps experts accept. The authors report that judges' written critiques "frequently identify substantial mathematical flaws while still assigning a passing or overly generous score" [O; other: LLM judges against PhD graders on LLM-written proofs; QEDBench2026].
- **Seeded errors.** The only seeded-error study found (abstract only): 24 single edits to 8 olympiad proofs that model graders had accepted; requiring two frontier graders both to pass at a mark of 5 of 7 accepted 13 of the 16 fatal or gap edits, "though a grader quoted the edited passage in each". At a mark of 7 they rejected every fatal edit, and most harmless ones too [O; other: two LLM graders on edited olympiad proofs; VerifGap2026].
- **Finding and locating.** On 200 olympiad-level responses annotated step by step by PhD experts (more than 500 hours), the best verifier reached 89.7 balanced accuracy on whole responses but 70.6 at locating the first error; weaker verifiers call nearly every step correct [O; other: LLM verifiers; Hard2Verify2025]. On research papers with 91 known errors, the best model in 2025 found 21.1% of them with 6.1% precision [O; other: LLMs on published papers; SPOT2025].
- **Shared blind spots.** Across 71 models on 14,042 multiple-choice questions, when two models were both wrong they chose the same wrong answer about 60% of the time; errors were more correlated within a provider and among larger models [O; other: LLMs on multiple-choice benchmarks; Kim2025]. In the Open Proof Corpus, three of four judges were least accurate on their own model's proofs; QEDBench found self-preference in scores negligible [O; OPC2026, QEDBench2026].
- **On learners' proofs, the error can run the other way.** On 30 student submissions to one proof question in a computer-science course, an o3-mini grading pipeline agreed with teaching assistants on 63–67% of subproblem gradings, against 87% between the assistants; it found real mistakes but graded them harshly, demanded steps the course lets students skip, and marked down approaches different from the instructor's [O; undergraduates' submissions, graded by teaching assistants and a model; Mahinpei2026].

No study was found that measures any check's miss rate on material that is about 95% correct, as Archē's library would be. QEDBench's material was two-thirds correct; the seeded-error study had 16 fatal or gap texts.

**Arithmetic** [I]. If QEDBench's best-judge rates held for Archē's proofs and 5% of agent-written proofs were flawed, about 2% of proofs the judge passed would still be flawed and about 9% of valid proofs would be held back. At QEDBench's own base rate (a third flawed), about 1 in 6 passed proofs is flawed. The rates come from another level and other models, and QEDBench shows they differ by field.

**Bears on.** H8, H10, H20, H22, P3, P4; Q25, Q42, Q93, Q95, Q123, Q126, Q143, Q164.

**Against.** H20 as a system that checks a typed proof unaided at university level: on this evidence an AI judge cannot carry that alone. H8's "who or what produced a proof does not matter" in review: a model reviewing its own family's work is the cheapest and, on one benchmark, the weakest check.

**Means for Archē.** An AI reading is a screen, not a certificate. It should be from a different model family from the writer, calibrated per field, and logged by what it flags, not only by its score. Its miss rate can only be known by seeding errors into Archē's own units. How a judge reached its verdict (rule, formal check, model, person) is a different guarantee each time and belongs on the evidence record (Q143) [I].

**Confidence.** Medium that AI judges are unreliable alone at this level today. The rates are 2025–2026 model versions and will drift; the direction of error depends on field and rubric.

### K6. Human review is a plausibility reading by one person against an assumed background

**Found.**

- **Agreement.** In the Open Proof Corpus (more than 5,000 machine-written competition proofs, 43% correct), about 10% were graded twice by former olympiad participants, who agreed on correctness 90.4% of the time. The authors' estimate of about 5% individual error assumes independent, symmetric errors and cannot see errors both missed. After several hundred proofs, graders also saw a model's summary of possible issues, with no verdict; they said it improved their efficiency and accuracy, and agreement between that model and the humans did not change significantly when the summaries were introduced [O; other: former olympiad participants grading LLM proofs; OPC2026]. On school and competition solutions, three PhD-level annotators agreed unanimously at the first round on the location of the first error for 47.8–66.7% of erroneous solutions, and about 30% of solutions were dropped for lack of consensus [O; other: PhD-level annotators; ProcessBench2024].
- **What referees do.** In 95 interviews (87 with journal editors) and more than 100 referee reports, mathematicians said they do not read line by line; they look for the "turning points", skip what seems plausible, and place responsibility for correctness on the author ("I open to page 37, because I know that this is where the action has to be") [T; mathematicians; Greiffenhagen2024].
- **Standards differ.** Eight mathematicians broadly agreed on most of eight number-theory arguments but split 2–5–1 on a five-line student proof that skipped a step, because they did not know what a transition-to-proof course lets students assume [O; mathematicians, n=8, think-aloud; Weber2008]. A survey of 109 research mathematicians reported substantial disagreement on one calculus proof (search snippet only; the paper is closed) [Inglis2013].
- **Time.** QEDBench reports more than 1,000 hours of PhD grading for more than 1,300 proofs, most graded twice: roughly 20–25 minutes per grading act and about 46 minutes of expert time per proof [I, from O]. Hard2Verify took more than 500 hours for 200 olympiad responses [O]. Checking one machine-written algebra hint took 37.6 seconds [O; Pardos2024].
- **Solving first or verifying.** No study in mathematics compares a reviewer who works the problem before seeing a draft with one who checks it. Outside mathematics the evidence is mixed: 2,784 online adults reviewing simulated AI pre-annotations caught 31% of errors that needed understanding of the rules against 82% of spelling errors, with no arm working from scratch [C; other: adult crowd workers; Beck2025]; editing a parser's output anchored annotators (abstract only) [Berzak2016]; a review of hospital double-checking found insufficient evidence either way, and few studies separated independent from primed checks (abstract only) [Koyama2020].

**Bears on.** H8, H10, P4; Q25, Q100, Q137, Q164.

**Against.** P4's "reviewed by a human" read as "checked line by line" or as one fixed standard.

**Means for Archē.** "Reviewed by a human" can honestly claim: one named reader, within their area, read it against a stated background and found no error. A unit must state what it assumes known, or two careful readers will disagree on whether a step is a gap [I]. With one reviewer and tens of minutes per proof, reviewing every proof is not possible beyond a small library; a sampled review is a claim about a batch, and must say so (Q100). A model's issue summary given to the human reviewer, without a verdict, is a measured precedent for cutting review time [O; OPC2026].

**Confidence.** Medium. Agreement figures are competition-level; the referee evidence is testimony; the solving-first question is open.

### K7. Machine-written keys and hints fail at measurable rates, and checking the final answer misses wrong steps

**Found.** ChatGPT-3.5 hints for about 75 college-textbook algebra and statistics problems failed a quality check in about 32% of cases (25–47% by subject), rated by six undergraduates (Fleiss' kappa 0.86–0.93); every failed hint had a wrong answer and wrong work. Taking the most common final answer of 10 generations cut wrong final answers to 0–13% by subject [O; other: model-written hints rated by undergraduates; Pardos2024]. But a correct final answer can hide a wrong step: among solutions whose final answer was correct, PhD-level annotators found an erroneous step in 3.5% (grade-school), 18.8% (MATH), 32.2% (OlympiadBench) and 51.8% (Omni-MATH) [O; other: PhD-level annotators on LLM solutions; ProcessBench2024].

**Bears on.** H8, P3, P4; Q71, Q136.

**Means for Archē.** A key checked by majority of answers is a check of the answer, not of the worked solution. Worked keys need a check of each step: a formal proof, a template family resting on one proved lemma, or a person. No university-level study of machine-written exercises was found.

**Confidence.** Medium; the model in Pardos is old and the material below Archē's level.

### K8. The three content states cannot stand as three bare words

**Found** [I, from K1–K7]. "Machine-checked" in P4 covers at least four different claims of very different strength: a formal statement is proved (near-certain, K2); it says what the sentence says (uncertain, K1); the formal proof follows the taught proof (rarely checkable, K3); a model read the text and found no error (a screen with a large miss rate, K5). Run together, one word on a unit would claim the strongest of these while delivering the weakest. No check of any kind has a measured catch rate for explanations, techniques or prerequisite lists, so for those kinds no state above draft has measured backing. "Reviewed by a human" is one reader's plausibility reading against an assumed background (K6).

**Bears on.** P4, H10, H22; Q42, Q100, Q101, Q143, Q164.

**Against.** P4 as written.

**Means for Archē.** Section 3 proposes a ruling.

**Confidence.** Medium. The ruling is provisional: the reports on D (how results are certified between people), H (what learners infer from labels) and the design question on judging proofs have not yet been read by this report.

### K9. Cost does not force P3; reliability and latency do

**Found.**

- **Judging a proof.** On 200 olympiad proofs with a reference solution supplied, judging cost $0.16 per proof with Claude Opus 4.7, $0.035–$0.14 with Gemini 3.1 Pro and $0.0016 with an open model (GPT-OSS-120B); two cheap judges and a trio of three cheap models were statistically no worse than the frontier judges on agreement with expert pass or fail (0.855–0.875), though a fail-everything rule already scores 0.715 and frontier judges kept an edge on ranking. The author states no transfer to judging without a reference [C; other: LLM judges against expert grades on olympiad proofs; CostJudge2026]. Quadrupling one model's reasoning tokens (about 2,400 to 10,400 per judgement) quadrupled cost and left agreement unchanged; for another model, more effort helped [C; CostJudge2026]. In the Open Proof Corpus, judging 292 proofs cost $3.79 to $135.47 by model, about $0.01 to $0.46 per proof (whether this covers one or five samples is not stated) [O; OPC2026].
- **Today's prices.** Per million tokens, input and output: Claude Opus 5.5 $4 and $20; Sonnet 5.5 $2 and $10; Haiku 5.5 $0.10 and $0.50 (prompts up to 100,000 tokens); Fable 5.2 $8 and $40; cached input reads $0.20 (Opus) and $0.10 (Sonnet); batches at half price, without an answer within a sitting [O; provider's price table, copy of 3 November 2026; AnthropicPrices].
- **Arithmetic for Archē** [I]. Taking a 300-word proof as about 450 tokens, a fixed prefix (instructions, rubric, statement, one or two reference proofs) of about 3,000 tokens, and 2,500–10,000 output tokens (borrowed from the olympiad judging above): one judged proof costs about $0.06–$0.21 with Opus 5.5, $0.03–$0.11 with Sonnet 5.5, $0.002–$0.005 with Haiku 5.5. One to three judged proofs a day for a year costs a learner about $20–$230 with Opus, $11–$120 with Sonnet, $1–$6 with Haiku; three judges for a consensus triple it. A live hint turn costs about $0.02–$0.13. Advertised rates for PhD-level proof review of $40–$140 an hour (search snippets only) and 0.4–0.8 hours per proof put a human grading at about $15–$110.
- **Latency** [I]. At the speeds reported for current models (snippets only, not re-read: about 30–244 tokens a second, 2–18 seconds to the first token), 2,500–10,000 output tokens take roughly 15 seconds to 5 minutes.
- **Authoring.** Meta FAIR formalised a 500-page graduate textbook into Lean (340 target theorems and definitions, 5,900 declarations) in one week with about 30,000 agents: $430,000 of tokens without caching, an estimated $100,000 with caching, about $300 per target with caching. Maintainer agents (refactoring, repairing) used 54% of input tokens, provers 30%, review agents 6% [O; no people studied; TextbookFormal2026]. A research formalisation used 30 billion tokens over 63 days, 90.7% of input served from cache [O; MIPstarRE2026]. A cheap model with feedback from Lean proved 86.9% of a 244-theorem competition test set for $1.44 in total [O; other: Lean benchmark; Veritas2026]. No study measured the cost of writing an explanation or an exercise set.
- **Trends.** The price of reaching a fixed benchmark score fell 9× to 900× a year by benchmark (Epoch AI, which excluded reasoning models from its per-token analysis) [O; EpochTrends2025]; a 2026 analysis finds about 5–10× a year for frontier models, while the price of running the frontier rises with model size and reasoning [O; PriceProgress2026]; on hard competition mathematics the cost of a correct answer fell about 3× a year (known only from the 2026 paper's account) [Erol2025].

**Bears on.** H20, H25, P3; Q93, Q95, Q118, Q165.

**Against.** Not against P3, but against cost as its reason: at these prices a year of judged proofs is affordable under H25's "at cost". What binds is that no judge is shown reliable at university level (K5) and that a judgement takes up to minutes.

**Means for Archē.** The choice is not "live AI or none". Authoring-time spending on reference proofs and rubrics is what lets a cheap model judge at use. Feedback that arrives later in the same sitting, while the learner moves on, lies between live judging and an overnight batch [I]. A cost per act should be estimated before launch the way every costed study did: run each act on 50 to 200 sample units, log tokens, multiply by prices, and re-price yearly, budgeting in capability tiers and tokens per act rather than dollars [I]. Formal and human checking, not AI prose, set the library's cost, and maintaining a formal library costs more compute than writing it.

**Confidence.** Medium on orders of magnitude. The token counts are borrowed from olympiad judging by other models; no Claude 5.5 model was measured on undergraduate proofs; latency rests on snippets.

### K10. Typed formulas can be checked by rule, with known blind spots

**Found.** STACK, a widely used assessment system, offers a ladder of equivalence tests from identical parse trees to algebraic equivalence (does `simplify(a − b) = 0`?) and equivalence under renaming of up to four variables. Its documentation lists failures: algebraic equivalence cannot establish Cardano's identity (∛(√108+10) − ∛(√108−10) = 2), can fail on floats, and can time out on large exponents; sets of equations are compared only structurally. Property checks are possible through predicates the author writes [O; no people studied; STACKdocs]. WeBWorK compares a typed formula with the key at five random points in [−2, 2] to a relative tolerance of 10⁻⁴, so an answer that agrees with the key on the sample passes [O; no people studied; WeBWorKsource]. Zero-equivalence is undecidable for expression classes with exp, sin and absolute value (Richardson's theorem, stated from memory) [I].

**Bears on.** H22, P3; Q76, Q143.

**Means for Archē.** Typed formulas need no live AI, but each item must state which sense of "equal" it checks, and that sense is part of what the item measures. Items whose answer is an object with a property (the case study's "a closed subset of the plane whose projection is not closed") need a predicate written and tested per item, a making cost under P3. No measured rate of wrong acceptance or rejection on real answers was found.

**Confidence.** High on the mechanisms (documentation and source code).

### K11. Proofs entered in a controlled language can be checked by rule, but only short first-year proofs so far, and at a cost to the learner

**Found.**

- **Diproche** checks German proofs in a controlled natural language by formalising them and running a prover that accepts only steps elementary enough for the exercise. In a first-semester course of 228, about 57% (number theory) and 51% (set theory) of sampled attempts were accepted, and a further 16% were flagged for form but might have been accepted by a human corrector. Of 127 respondents, 63% did not find entry easy, 19% said they could often recognise their mistake from the system's message, and 59% spent more time on proofs because of it; 27% agreed it improved their understanding of proofs (self-report) [O; undergraduates; Carl2022].
- **Waterproof** (a controlled language over the Rocq prover) was optional in two groups of a first-year course at Utrecht: of 34 consenting students, 16 did five exercises or more, and use faded after week 3. Its effect on the first quiz grade was positive but not significant (p = 0.10). Active users' paper proofs showed more explicit witnesses and announced cases, which the grading rubric did not register [O; undergraduates; Otte2026].
- **Lean workshops.** At a selective UK university, 7 students who attended voluntary Lean workshops wrote interview proofs with more precise language and more explicit breakdown into subgoals; the Lean group's exam scores were higher, which the authors attribute to extra voluntary mathematics time [O; undergraduates; ThomaIannone2022].
- **Verbose Lean.** Its developer reports from five years of teaching that standard Lean syntax "does take time, so this issue prevents using a proof assistant on the side of a regular course with no dedicated time", that the controlled language's goal "is not to be easier to write, it is to be easier to transfer to paper", and that the main difficulties (formal mindset, finding things in the library, type-theoretic encodings) are not eased by it. A student's "0 < 1" is read in the natural numbers by default [T; other: teacher-developer; Massot2024].
- **Handwriting and speech.** In 2005, 48 students entered short formulas more slowly and with more errors in a menu-based equation editor than by handwriting or speech, but no recogniser ran; school pupils typing linear text into a tutor took about twice as long as with a stylus and learned as much [C; undergraduates, school pupils; Anthony2005, Anthony2007]. On the CROHME 2023 benchmark of single handwritten expressions, the best listed system recognised 82.3% exactly (as reported by another paper) [O; other: benchmark; Seitz2025].

No study compared typed linear notation by fluent adults with the alternatives, and no rule checker was found for proofs at Archē's level (for example the tube lemma).

**Bears on.** H12, H19, H20, P3; Q93, Q96, Q127, Q158.

**Against.** H19's "the interface stays out of the way" for rule-checked proof entry: most respondents found it hard to write and its messages hard to use. H20 at Archē's level is unevidenced: every checker read works on first-year material.

**Means for Archē.** Rule-checked proof entry fits P3 and carries teaching gains in explicitness, but needs per-area language and prover tuning, per-exercise automation settings (which steps the system fills in), and continuing upkeep of error messages; it is a making cost and a second skill for the learner. Explicitness counts (witnesses introduced, cases announced) are a cheap signal of proof-writing habit that needs no judge of correctness [I]. Photographed handwriting cannot be the only route if the transcription is itself evidence.

**Confidence.** Medium on first-year material; low on transfer to Archē's level and audience.

### K12. Accessibility fixes the storage form; how a blind learner writes a proof is unstudied

**Found.** MathCAT, the library that the main screen readers use for mathematics, produces speech, braille (Nemeth, UEB and others) and navigation from MathML; its README describes no other input [O; no people studied; MathCAT]. A co-designed equation editor (one blind and one sighted researcher) reports that linear read-aloud forces the listener to hold terms in memory, and that one screen reader reads √(3i) − 2i and √(3i − 2i) identically [T; other: two co-designers; GeSeo2024]. In 2023 Lean developers called accessibility of Lean's editor panel "pretty tragic"; one doubted the usual editor as a start for blind users and noted that Unicode in braille-display software needed checking [T; other: Lean developers; ZulipScreenReaders]. No study was found of how blind mathematicians write proofs, of the accessibility of mathematical diagrams, or of how faithfully LaTeX converts to MathML.

**Bears on.** H10, H19, H20; Q66, Q96, Q127.

**Means for Archē.** Formulas must be stored as structure-preserving source with a tested conversion to MathML, never as images [I]. Content carried only by a figure is lost to a blind learner unless the text also carries it [I]. If formal Lean entry is ever the only reliable judged route, it cannot be assumed usable without sight. The library's choice between ASCII commands and Unicode symbols matters for braille as well as for rendering [I].

**Confidence.** Low: two design and forum sources; the gaps are the main finding.

### K13. Libraries that keep identifiers stable use opaque tags; none records a split by machine

**Found.**

- **Opaque tags.** The Stacks project gives each item a four-character tag that "will always point to the same mathematical result". Its tags file has 21,446 live tags and 67 retired ones kept as commented lines, 58 with a prose reason ("Taken out as an exact duplicate of 00CR"; "Result was wrong", once). When a remark became a lemma the tag stayed [O; no people studied; StacksTags]. All 403 distinct Stacks tags cited from Mathlib (596 citations) are live [O; MathlibRepo].
- **Names from content.** Mathlib names a theorem by its conclusion and hypotheses, so changes bring renames: hundreds to about 1,500 dated deprecations a month (K4) [O; MathlibRepo, MathlibNaming].
- **Merges and splits.** Wikidata turns a merged item into a redirect ("Never reuse merged items for other things") and bots re-point statements to it; splitting is a separate, manual procedure [O; WikidataMerge]. Mathlib's aliases map one old name to one new. No system read records a split in machine-readable form; Stacks records merges only in prose.
- **Fixed tag, changing content.** Stacks tag 005A (the definition of quasi-compactness) has three "changed the statement" events under the tag, one in 2021 reworded from a reader's comment ("Formulate using subcover"); the event type is the same for rewording and formatting. Its statistics list 2 direct users and 137 indirect, so its dependency graph records explicit references, not uses of a term (our inference from the counts) [O; StacksTag005A].
- **Sub-unit addresses.** Stacks tags items of lists (440) and equations (688) but never a proof or a proof step. Mathlib cites parts of Stacks items in free-text comments in 255 of 596 citations ("(1) <=> (3)", "following the second proof"). In Mathlib's own famous-theorem lists, one textbook theorem maps to several declarations in 21 of 100 entries [O; StacksTags, MathlibRepo].
- **Pointers to the unwritten.** Mathlib checks on every build that its outside lists name declarations that exist and are not deprecated, and prints the replacement [O; MathlibRepo]. Its list of undergraduate topics has 130 empty entries out of about 563; blueprints mark items "not ready"; π-Base requires a missing property to be "added before or alongside" [O; MathlibRepo, LeanblueprintREADME, PiBase].

**Bears on.** H4, H10, H11, H17, P5, P6; Q06, Q11, Q104, Q110, Q125, Q135, Q153.

**Means for Archē.** Identifiers that survive are opaque and never reused, with a register of retirements whose reasons are typed (split into, merged into, wrong, duplicate of), which no library read has [I]. A permanent identifier does not freeze content: a change of meaning needs its own event type and a search for dependants by term use, not only by explicit reference. Sub-unit addresses are needed in practice and kept informal everywhere. Mathlib's check of outside lists shows how pointers can be kept current mechanically. None of these systems holds learner records, so how records follow a split is untested.

**Confidence.** Medium to high on the counts (machine counts reproduced by a second agent); low on transfer to a library that agents split often.

### K14. What existing libraries hold: separate alternative proofs, facts about single objects, and disclosure of AI use

**Found.**

- **Several proofs.** ProofWiki keeps numbered proofs as subpages of a theorem (eight for Pythagoras, not grouped by idea). Mathlib's Archive holds Zagier's proof of the two-squares theorem as a separate declaration, independent of the main proof by unique factorisation in ℤ[i]. Stacks proofs carry no tags; 10 of its 15 retired equation tags went when a proof was replaced or removed [O; ProofWikiPythagoras, MathlibRepo, StacksTags].
- **Structured facts.** π-Base holds 227 spaces, 251 properties, 948 theorems of the form "conjunction of properties implies one property", and 2,146 asserted traits out of 56,977 space–property pairs. It "does not support meta-properties"; behaviour under products is prose on property pages, and a space is related to its factors only in prose [O; no people studied; PiBase].
- **Entry gates.** π-Base refuses a trait or theorem "already deduced by existing theorems", asks that a new property come with traits or theorems deciding it for several spaces, and that a new space give an example not yet represented [O; PiBase].
- **Provenance.** π-Base asks contributors to disclose AI tools used, closes "unedited output of an AI tool" without review, and gives the reason that "tools make different mistakes than humans, so knowing this makes it easier to spot common errors" [O; PiBase].
- **Exercises as items.** Stacks gives exercises (386) and examples (449) the same permanent tags as lemmas [O; StacksTags].

**Bears on.** H4, H5, H6, H8, P5, P8; Q13, Q106, Q120, Q121, Q122, Q124, Q133.

**Against.** H8, for review: a curated library treats who or what produced a unit as information the reviewer needs. P8's premise in part (K3).

**Means for Archē.** No library read assembles proof variants for each reader, or groups proofs by idea. A structured database of facts about products would go beyond anything found (Q133). π-Base's rule "store only what cannot be derived" doubles as a gate against duplicates. Provenance should be recorded on every unit even if it is not shown.

**Confidence.** Medium: one page or one example in several places; the π-Base counts are machine counts.

## 3. A proposed ruling on what each content state may claim

The scouting report gave field K the ruling on what each content state may claim, taking findings from D, H and the design question on judging proofs. Those reports were not available to this session, so this ruling is provisional. It rests on K1 to K8 and is this report's inference [I].

1. **A state is a claim about one stated check, not about a unit.** A unit carries one entry per claim: the claim, the check that supports it, and when it ran. What the learner sees is computed from these.
2. **Draft** claims nothing.
3. **Machine-checked** is kept for formal checks and always names what is proved:
   - "Formal statement proved": a comparator-style pass against a reviewed statement file, with only the standard axioms and no `sorry`.
   - "Formal statement matches this sentence": earned only by a named fidelity check (a person's reading, or two independent formalisations proved equivalent, with the unresolved pairs read by a person). Until then the unit says "the match between this sentence and the formal statement has not been checked".
   - "This proof is formalised step by step": only where Archē's own Lean proof is aligned to the taught proof.
   - A repaired formal statement loses its fidelity claim until re-checked (K4).
4. **An AI reading is not "machine-checked".** If shown at all, it reads "read by a model; no error found", carries the model family, and is backed by that check's miss rate measured on seeded errors in Archē's own units. Without such a measurement it should not be shown as a state.
5. **Reviewed by a human** claims: one named reader, within their declared area, read the unit against its stated background and standard and found no error. It does not claim a line-by-line check. If review is sampled, the state is a claim about a batch and says so. A unit beyond any available reviewer's area stays below this state.
6. **Explanations, techniques, prerequisite lists and other prose** have no machine check with a measured catch rate. For them only "draft" and "reviewed by a human" are honest today.
7. **How a learner's answer was judged** (by rule, formal check, model or person) is recorded on the evidence with its own words, kept apart from these content states (Q143).
8. **Provenance** (which agent or person wrote it, from which source) is recorded on every unit.

What this ruling leaves to the owner: whether a unit whose sentence-match is unchecked may unlock a theorem (Q42); how much review to buy; whether an AI reading is shown at all.

## 4. The case study's questions

Forty-four of the case study's questions name field K. Blocking questions are in bold. "Answers in part" means the field gives evidence that narrows the options without settling the question.

| Q | Verdict | What the field says | Where |
|---|---|---|---|
| Q06 sub-unit addresses | in part | Libraries need them and keep them informal: Stacks tags list items and equations, never proofs or steps; Mathlib cites parts in free text (255 of 596 citations). | K13 |
| Q11 identifiers when units split | in part | Opaque, never-reused tags with retirement lines survive (403 of 403 cited tags live); names from content churn (455–1,476 deprecations a month). Merges have machine-readable precedents (Wikidata redirects, Mathlib aliases); splits have none; no system holds learner records. | K13, K4 |
| Q13 proof variants | in part | Fixed texts numbered as subpages (ProofWiki) or separate declarations (Mathlib Archive); none assembles step variants per reader. | K14 |
| Q24 technique context with no proof held | does not bear | — | — |
| Q25 tagging proof steps | does not bear | No study of agreement on technique tags. Nearest: three PhD annotators were unanimous on the first error in 48–67% of erroneous solutions; expect low agreement and measure it. | K6 |
| Q42 does state gate reach | in part | Sizes the risk only: an unreviewed agent proof at upper-undergraduate level failed experts about a third of the time; one that also passed an AI judge would still be flawed about 1 in 6 at that base rate. The ruling is the owner's. | K5, 3 |
| Q66 figures and their non-visual form | in part | Formulas need MathML-level structure; images carry nothing. Nothing read on figures or interactive pieces. | K12 |
| Q71 trusting generated items and keys | in part | Machine hints failed 25–47%; majority of answers bounds the answer, not the steps (3.5–51.8% wrong steps behind right answers). | K7 |
| Q76 checking a typed formula | in part | CAS tests and sampling, each with documented blind spots; each item must state its sense of equality; property items need per-item predicates. | K10 |
| **Q93** who judges a written answer | in part | Entry: rule-checked controlled languages work for first-year proofs only. Cost: cents or less. Reliability: AI judges lenient at university level, harsher on students' proofs. Latency: seconds to minutes. What blocks is reliability, which #12 owns, and the owner's ruling on P3. | K5, K9, K11 |
| **Q95** recognising techniques in a typed proof | does not bear, beyond cost | No study measured technique recognition. Graders passed most "announced omission" edits at a lenient mark (abstract only). A tagging call would cost cents. | K5, K9 |
| Q96 how a learner writes mathematics | in part | Handwriting beat a menu editor without recognition; recognition of single expressions about 82%; controlled-language entry is checkable but hard to write; nothing on fluent typed notation by adults. | K11 |
| Q98 what a passing Lean item shows | in part | Only that the statement is provable from what was available; axioms can be restricted, lemmas used cannot be policed reliably. | K3 |
| **Q99** sentence matches formal statement | in part | Every measured check errs: back-translation passes about a third unfaithful; two-judge criterion agrees 91.5% with humans; machine equivalence of two formalisations 98% precise at about 48% recall; human readers agree 70–91%; human-written benchmark statements 31.8% wrong. A layered screen with a person adjudicating is the best supported. | K1 |
| **Q100** what human review covers | in part | Tens of minutes of expert time per proof; referees read for plausibility; a sampled review is a batch claim. Section 3 proposes the wording. | K6, 3 |
| Q101 state per unit or per claim | in part | Per claim: the checks are of different strength; no machine check covers explanations or techniques. | K2, K8, 3 |
| Q102 machine-checked for a proof by another idea | in part | Mathlib keeps one proof by intent; step alignment done once, in geometry, with an oracle, at about $16 per proof. | K3 |
| Q103 Mathlib's definition or Archē's own | in part (inference) | A cover-only project must avoid importing Mathlib's compactness; a bridge must be re-checked at each upgrade. | K3 |
| Q104 the fallback of H11 | in part | Mathlib's cut differs from textbooks (one to many) and its names churn. | K4, K13 |
| Q105 own words and licence | does not bear | Law, out of scope. | — |
| Q106 build order | in part | Drafted lists of unwritten targets are normal practice (Mathlib's lists, blueprint "not ready"); nothing on which order works better. | K13 |
| Q107 following upstream | in part | Monthly releases, aliases kept about six months, breaks from automation changes, bisection to the first bad commit; no hours measured. | K4 |
| Q110 clusters | in part | Chapters and files are mutable groupings; identifiers outlive them. Library-neutral outside identifiers (Wikidata, as Mathlib uses) could detect that two runs met the same unit. | K13 |
| Q118 help without live AI | in part (cost) | A live hint turn costs about 2 to 13 cents; an authored ladder is paid once. Nothing on how well hints work. | K9 |
| Q120 exercises as items | in part | Stacks gives exercises permanent tags like lemmas; nothing on evidence targets. | K14 |
| Q121 what must exist before a theorem is offered | in part | π-Base's entry gate for properties and spaces is a precedent for facts; nothing for proofs or explanations. | K14 |
| Q122 admitting further proofs | in part | π-Base refuses what is derivable; no library has a rule for further proofs of a proved theorem. | K14 |
| Q123 unsourced statements and proofs | in part | Agent proofs failed experts 32% (university) to 57% (competition); an AI second reading misses much of that; only a formal check or a person backs them. | K5 |
| Q124 notation contract | in part | Written conventions, reviewers, code linters, shared macro files; nothing checks notation in prose. | K14 |
| Q125 completeness of must-know lists | in part | For formal proofs, dependencies can be derived from constants used; hand-written lists are unchecked; explicit-reference graphs undercount (2 direct users against 137 indirect). Nothing for prose. | K3, K13 |
| Q126 recourse when a check rejects a correct answer | in part | AI judges failed 8.8–16% of expert-passed proofs and penalised unfamiliar approaches; a recourse path is needed; nothing on learners' flags. | K5 |
| Q127 does a learner write Lean | in part | Voluntary uptake low; full Lean needs dedicated hours by a teacher's account; controlled language eases transfer to paper; the standard editor was poorly accessible without sight in 2023. | K11, K12 |
| Q131 upstream more general than taught | in part | Mathlib prefers the general form; Archē's own restatement can be proved from upstream and checked for equivalence, then re-built at upgrades. | K3, K4 |
| Q133 structured facts | answers | The nearest database holds properties of single objects and implications between them; products only in prose. Option (c) exists and shows its limit. | K14 |
| Q135 what goes stale after a change | in part | A permanent tag's statement was reworded three times; events do not separate meaning from formatting; reference graphs miss implicit users. | K13 |
| Q136 who writes the units | in part | Agent-written proofs fail at measured rates; maintenance dominates agent compute; a curated library requires a human to vouch. | K5, K9, K14 |
| Q137 what "reviewed" claims about the reviewer | in part | Referees check where they know the difficulty lies; experts graded in their own areas; supports "reviewed only within declared areas". | K6 |
| Q143 recording how an answer was judged | in part | Judges err in different directions by field and population; supports a separate recorded dimension. | K5 |
| Q144 recording what was shown | does not bear | — | — |
| Q148 keeping a learner's writing | does not bear | — | — |
| Q153 references to the unwritten | in part | Precedents for each option: π-Base forbids dangling references; Mathlib's lists hold empty entries checked once filled; blueprints mark "not ready". | K13 |
| Q158 linear or outline display | does not bear | — | — |
| Q164 second agent standing in for review | in part | Against an unmeasured stand-in: errors correlate across models, judges are worse on their own family's proofs in one benchmark, a grader quoted a planted error and passed it. A model's issue summary for a human reviewer is a measured precedent. | K5, K6 |
| Q165 what AI may cost | in part | Orders of magnitude per act and per unit, and a method to estimate them before use. | K9 |

## 5. What was left out, and follow-ups

**Not covered or not read.** The official CROHME 2023 report; any accuracy figure for transcribing photographed handwritten proofs; usability studies of formula editors for adults; Lurch, Naproche, Edukera and the 2025 survey of proof assistants in teaching; Nemeth against UEB braille for advanced mathematics, diagram accessibility, and LaTeX-to-MathML fidelity; the blueprints of the large Lean projects; FormalMATH, PutnamBench and miniF2F corrections; the 2026 benchmark of research-paper proofs with author-corrected errors (arXiv 2605.20531), which is the best next measurement on mostly-correct material; the published compute of AlphaProof, Kimina and DeepSeek-Prover; ProofBench's costs; Inglis et al. 2013 in full (closed access); LMFDB's and OEIS's identifier policies; the Stacks style guide.

**Proposed follow-ups**, each small enough for one session or one prototype:

1. *Seeded-error audit.* Plant fatal, gap and harmless edits in 50 finished units and measure each check's catch rate (AI judge by family, a second agent, a person), per field and per kind of content. This is the only way to get miss rates on Archē's material (K5, K8).
2. *Fidelity pilot.* Formalise 20 Archē statements twice independently, prove equivalence by machine, and record certification rate and human minutes for the rest (K1).
3. *Judging pilot.* Run 50–200 undergraduate proofs through Haiku, Sonnet and Opus 5.5, with and without a reference proof, logging tokens, latency and agreement with two human graders (K5, K9).
4. *Step-alignment pilot.* Formalise the case study's three proofs of the product theorem step-aligned in Mathlib topology; measure effort and fragility at one upgrade (K3, K4).
5. *Accessibility check.* Convert a sample unit to MathML and test it with MathCAT and a screen reader; seek a blind mathematician's account of writing proofs (K12).
6. *Upgrade cost.* Keep a small Archē Lean project on a moving Mathlib for three months and log hours (K4).

## 6. What the findings say about each hypothesis

Only hypotheses the findings bear on are listed.

| Hypothesis | Verdict from this field |
|---|---|
| H4 kinds of unit | Sharpened: libraries tag exercises and examples as items; formal units split one textbook statement into several (K13, K14). |
| H5 many proofs | Supported as possible, not as practice: libraries keep alternatives as separate items, ungrouped (K14). |
| H8 who produced it does not matter | Against, for review: provenance predicts errors and a curated library requires disclosure; judges are weaker on their own family's work (K5, K14). |
| H10 git, validated, checked against Lean, reviewed | Sharpened and partly against: "checked against Lean" certifies a formal statement, not the sentence (K1, K2); formulas must be stored as structure for accessibility (K12). |
| H11 source universe and fallback | Sharpened: Mathlib's statements bring its cut, generality and churn (K4, K13). |
| H12 where Archē starts | Every proof checker read works below this level (K11). |
| H19 the interface stays out of the way | Against for rule-checked proof entry as studied (K11). |
| H20 the system checks a typed proof | Not supported at Archē's level by any judge read (K5, K11); cost is not the obstacle (K9). |
| H22 a faithful profile | Each way of judging carries its own bias, which the evidence record should name (K5, K10). |
| H25 AI at cost | Supported as affordable: judged proofs cost about $1–$230 a learner-year (K9). |
| P3 no live AI in an ordinary sitting | Cost does not require it; reliability and latency are the real limits; authoring-time references make cheap judging at use possible (K9). |
| P4 three content states | Against as three words; a ruling per claim is proposed (K8, section 3). |
| P5 one thing of one kind | Sub-unit addresses are needed everywhere and kept informal (K13). |
| P6 checkable reasons | Hand-written dependency lists go unchecked; derived ones are formal dependencies, not taught prerequisites (K3, K13). |
| P8 Archē's own Lean for alternative proofs | Supported in need (K3); its premise holds by intent, with exceptions (K14). |

## 7. Objections of the second agents, and answers

*To be written after the attack.*

## 8. Sources and how they were read

Each source is labelled by the better of the two readings made in this session. "Flag" marks a source that matters and was not read in full or in part; the owner may wish to fetch it.

### 8.1 Entry of mathematics on a screen

| Key | Source | How read | Flag |
|---|---|---|---|
| Anthony2005 | Anthony, Yang, Koedinger (2005). Evaluation of multimodal input for entering mathematical equations on the computer. CHI 2005 Extended Abstracts. <https://www.cs.cmu.edu/~lanthony/papers/anthony-et-al-CHI2005.pdf> | read in full | |
| Anthony2007 | Anthony, Yang, Koedinger (2007). Benefits of handwritten input for students learning algebra equation solving. AIEd 2007. <https://www.cs.cmu.edu/~lanthony/papers/anthony-et-al-AIEd2007.pdf> | read in full (second reader) | |
| AnthonyProject | Anthony. Multimodal algebra equation solving, project page, CMU. <https://www.cs.cmu.edu/~lanthony/research/multimodal/index.html> | read in full | |
| Seitz2025 | Seitz, Lengfeld, Timofte (2025). The return of structural handwritten mathematical expression recognition. arXiv:2508.19773. | read in part (evaluation, Tables 1–2, limitations) | |
| CROHME2023 | Xie et al. (2023). ICDAR 2023 CROHME competition report. | known only from Seitz2025's account | flag |
| STACKdocs | STACK documentation, Answer tests: Equivalence. <https://docs.stack-assessment.org/en/Authoring/Answer_Tests/Equivalence/> | read in part (equivalence page) | |
| WeBWorKsource | openwebwork/pg, lib/Value/Formula.pm and lib/Value.pm. <https://github.com/openwebwork/pg> | read in part (comparison, test points, default flags) | |
| Carl2022 | Carl, Lorenzen, Schmitz (2022). Natural language proof checking in introduction to proof classes: first experiences with Diproche. EPTCS 354. arXiv:2202.08131. | read in part (system, submissions, questionnaire, conclusion) | |
| Otte2026 | Otte, Bos, Commelin, Portegies (2026). The educational proof assistant Waterproof in an introductory proof course. arXiv:2606.26809. | read in part (sections 2–5; appendices not read) | |
| ThomaIannone2022 | Thoma, Iannone (2022). Learning about proof with the theorem prover Lean: the abundant numbers task. IJRUME 8(1). <https://ueaeprints.uea.ac.uk/id/eprint/81058/1/Published_Version.pdf> | read in part (methods, Table 3, limitations) | |
| Massot2024 | Massot (2024). Teaching mathematics using Lean and controlled natural language. ITP 2024, LIPIcs 309. | read in part (sections 1–2, 7, notation passage) | |
| MathCAT | Soiffer et al. MathCAT README (crate 0.7.6-beta.4). <https://docs.rs/crate/mathcat/0.7.6-beta.4/source/README.md> | read in full (README only) | |
| GeSeo2024 | Ge, Seo (2024). StereoMath: an accessible and musical equation editor. ASSETS '24. arXiv:2501.01404. | read in part (sections 1–3, 5) | |
| ZulipScreenReaders | Lean Zulip, "Screen Readers in VS Code", 29–30 July 2023. | read in full | |
| IannoneThomaPerceptions | Iannone, Thoma. Interactive theorem provers for university mathematics: students' perceptions. Southampton eprint 477365. | search snippet only | flag |
| TranMinh2025 | Tran Minh, Gonnord, Narboux (2025). Proof assistants for teaching: a survey. EPTCS 419. | known only from Otte2026's account | flag |
| Wemmenhove2026 | Wemmenhove et al. (2026). Comparative analysis of student proof structure following the use of Waterproof. | known only from Otte2026's account | flag |

### 8.2 What a formal check certifies, and following upstream

| Key | Source | How read | Flag |
|---|---|---|---|
| lean-validating | Lean Language Reference, "Validating a Lean proof". <https://lean-lang.org/doc/reference/latest/ValidatingProofs/> | read in full | |
| LeanRelease4321 | Lean release notes v4.32.1 (July 2026). <https://lean-lang.org/doc/reference/latest/releases/v4.32.1/> | read in full (v4.32.2 not read) | |
| Faults2026 | Ammanamanchi, Bhat, Biderman (2026). Faults in our formal benchmarking. ICML 2026, arXiv:2606.29493. | read in part (sections 1–5, appendices G.6, H) | |
| Wu2022 | Wu et al. (2022). Autoformalization with large language models. NeurIPS 2022, arXiv:2205.12615. | read in part (4.4, 6.2) | |
| BeyondComp2026 | Zhang et al. (2026). Beyond compilation: evaluating faithful natural-language-to-Lean statement formalization. arXiv:2606.31002v4. | read in part (sections 2–5, tables) | |
| Poiroux2025 | Poiroux, Weiss, Kuncak, Bosselut (2025). Reliable evaluation and benchmarks for statement autoformalization. EMNLP 2025, arXiv:2406.07222. | read in part (section 3, 4.2, appendix A.2) | |
| Herald2025 | Gao et al. (2025). Herald: a natural language annotated Lean 4 dataset. ICLR 2025, arXiv:2410.10878. | read in part (pipeline, appendix D) | |
| Pistis2026 | Mao et al. (2026). Does the proof prove it that way? Faithful formalization of Elements proofs. arXiv:2608.15432. | read in part (evaluation, limitations, appendix A.3) | |
| Fonseca2017 | Fonseca, Zhang, Wang, Krishnamurthy (2017). An empirical study on the correctness of formally verified distributed systems. EuroSys 2017. | read in part (abstract, section 1, Figure 3) | |
| GrowingMathlib2025 | Baanen et al. (2025). Growing Mathlib: maintenance of a large scale mathematical library. CICM 2025, arXiv:2508.21593. | read in part (sections 1, 3, 5, 6, 8) | |
| DownstreamDashboard | Mathlib downstream report, snapshot of 30 November 2026. <https://leanprover-community.github.io/downstream-reports/> | read in full (one snapshot) | |
| ZulipDifferentProofs | Lean Zulip, "Different proofs for the same theorem", August 2025. | read in full | |
| LeanblueprintREADME | Massot. leanblueprint README. <https://github.com/PatrickMassot/leanblueprint> | read in part (commands, macros) | |
| MathlibPinnedSource | Mathlib/Topology/Defs/Filter.lean at the commit pinned in `lean/lakefile.toml`. | read in part (imports, assertion, definition) | |
| ArcheCI | This repository's CI run of 22 November 2026 (job timings via the GitHub API). | read in full | |
| MIPstarRE2026 | Lu, Deng, Zhu, Ji (2026). Long-horizon autoformalization of a core theorem underlying MIP*=RE. arXiv:2609.19814. | read in part (abstract, 2.1–2.2, appendix E.10) | |
| LeanArchitect2026 | Zhu et al. (2026). LeanArchitect: automating blueprint generation. arXiv:2601.22554. | search snippet only | flag |
| OssSecurity2026 | oss-security post on a Lean kernel soundness issue, 2 August 2026. | search snippet only | flag |
| AssertExistsDocs | Mathlib documentation, `assert_not_exists`. | search snippet only (use seen directly in MathlibPinnedSource) | |

### 8.3 What AI checks and human review catch

| Key | Source | How read | Flag |
|---|---|---|---|
| QEDBench2026 | Gonzalez et al. (2026). QEDBench: quantifying the alignment gap in automated evaluation of university-level mathematical proofs. ICML 2026, arXiv:2602.20629v3. | read in part (sections 1–4.2; appendices F, J, O; 124-page appendix otherwise searched) | |
| OPC2026 | Dekoninck et al. (2026). The Open Proof Corpus. ICLR 2026, arXiv:2506.21621. | read in part (sections 3–5.2, Tables 2, 3, 6, 7) | |
| ProcessBench2024 | Zheng et al. ProcessBench: identifying process errors in mathematical reasoning. arXiv:2412.06559. | read in part (3.2, Table 2, section 4) | |
| Hard2Verify2025 | Pandit et al. (2025). Hard2Verify: a step-level verification benchmark for open-ended frontier math. arXiv:2510.13744. | read in part (sections 1, 3, 5, Table 2) | |
| SPOT2025 | Son et al. (2025). When AI co-scientists fail: SPOT. arXiv:2505.11855. | read in part (abstract, sections 1–3) | |
| VerifGap2026 | Cheng (2026). The verification gap: auditing proof progress and repair on IMO 2026. MATH-AI workshop poster, NeurIPS 2026. <https://neurips.cc/virtual/2026/168514> | abstract only (full paper blocked) | flag |
| Kim2025 | Kim, Garg, Peng, Garg (2025). Correlated errors in large language models. ICML 2025, arXiv:2506.07962. | read in part (abstract, sections 1, 3, 4) | |
| Mahinpei2026 | Mahinpei, Druchyna, Horta Ribeiro (2026). When LLMs help and hurt teaching assistants in proof-based courses. arXiv:2602.23635. | read in part (sections 3–4.1) | |
| Pardos2024 | Pardos, Bhandari (2024). ChatGPT-generated help produces learning gains equivalent to human tutor-authored help. PLOS ONE 19(5). | read in part (methods, RQ1) | |
| Greiffenhagen2024 | Greiffenhagen (2024). Checking correctness in mathematical peer review. Social Studies of Science 54(2). | read in part | |
| Weber2008 | Weber (2008). How mathematicians determine if an argument is a valid proof. JRME 39(4). | read in part (author's manuscript: 4.1, 5.1, Table 1) | |
| Inglis2013 | Inglis, Mejia-Ramos, Weber, Alcock (2013). On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2). | search snippet only (closed; repository copy embargoed) | flag |
| Beck2025 | Beck, Eckman, Kern, Kreuter (2025). Bias in the loop: how humans evaluate AI-generated suggestions. arXiv:2509.08514. | read in part | |
| Berzak2016 | Berzak et al. (2016). Anchoring and agreement in syntactic annotations. EMNLP 2016. | abstract only | |
| Koyama2020 | Koyama et al. (2020). Effectiveness of double checking to reduce medication administration errors. BMJ Quality & Safety 29(7). | abstract only | |
| ArxivMathGrading2026 | Barkallah et al. (2026). Pseudo-formalization for automatic proof verification. arXiv:2605.20531. | search snippet only; not used | flag |

### 8.4 Cost

| Key | Source | How read | Flag |
|---|---|---|---|
| AnthropicPrices | Anthropic first-party API prices, as cached on 3 November 2026 in the provider's own reference bundled with this session's tools. | read in part (price table and notes) | |
| CostJudge2026 | Grayzel (2026). Cost-effective automated judging of natural-language mathematical proofs. arXiv:2608.00004v2. | read in part (sections 1–6, appendices A–F) | |
| MathArena2025 | Balunović et al. MathArena. arXiv:2505.23281. | read in part (4.3, Tables 5, 13) | |
| Goedel2 | Lin et al. Goedel-Prover-V2. arXiv:2508.03613. | read in part (3.2, Table 3) | |
| Veritas2026 | VERITAS: verifier-guided proof search for zero-shot formal theorem proving. arXiv:2606.19399. | read in part (second reader: abstract, 1, 3.3, limitations) | |
| TextbookFormal2026 | Gloeckle et al. (2026). Automatic textbook formalization. arXiv:2604.03071. | read in part (sections 1, 3, Table 2, appendix A) | |
| StrongPNT | Math Inc. Strong PNT project page. <https://math-inc.github.io/strongpnt> | read in full | |
| EpochTrends2025 | Cottier et al. (2025). LLM inference prices have fallen rapidly but unequally across tasks. Epoch AI. | read in part | |
| PriceProgress2026 | Gundlach, Lynch, Mertens, Thompson (2026). The price of progress. arXiv:2511.23455. | read in part (abstract, introduction) | |
| Erol2025 | Erol et al. (2025), cost-of-pass figures. | known only from PriceProgress2026's account | |
| JobPostings | Advertised rates for mathematics experts reviewing AI proofs (several listings). | search snippet only | flag |
| ArtificialAnalysis | Artificial Analysis model comparison pages (speed, time to first token). | search snippet only | flag |
| ProofBench | Ma et al. Reliable fine-grained evaluation of natural language math proofs. arXiv:2510.13888. | known only from CostJudge2026's account | |

### 8.5 Keeping a library of units

| Key | Source | How read | Flag |
|---|---|---|---|
| StacksTags | The Stacks project, "Tags explained" page and the `tags/tags` file (master, 30 November 2026). | read in full (page); read in part (file: every comment line read, all lines machine-counted) | |
| StacksTag005A | The Stacks project, tag 005A page, history and statistics. | read in full | |
| MathlibRepo | leanprover-community/mathlib4 at commit 84a7b3cf (30 November 2026): docs/*.yaml, scripts/yaml_check.py, scripts/check-yaml.lean, CI workflow, Archive headers, attributes machine-counted. | read in part | |
| MathlibNaming | Mathlib naming conventions. <https://mathlib.org/contribute/naming.html> | read in part | |
| ZulipDeprecation | Lean Zulip, "Deprecation policy" thread. | read in part (one of three cited threads) | |
| WikidataMerge | Wikidata, Help:Merge. | read in part | |
| KerodonTags | Kerodon, tags page. <https://kerodon.net/tags> | read in full | |
| Freek100 | Wiedijk, Formalizing 100 theorems (2026-11-01). <https://www.cs.ru.nl/~freek/100/> | read in part (header, counts, parsed list) | |
| PiBase | pi-base/data repository (CONTRIBUTING.md, spaces, properties, theorems), commit 3e5220e. | read in part (contribution rules read; files machine-counted) | |
| ProofWikiPythagoras | ProofWiki, Pythagoras's Theorem. | read in part | |
| LMFDBLabels, DART, StacksStyle | LMFDB label pages; Database of Ring Theory; Stacks style guide. | search snippet only or not read | flag |

## 9. How this report was made

*The run record and cost are completed at the end of the session.*

- **Plan** (main session): scope, five streams, questions routed.
- **Sweep and re-read** (workflow `wf_f59def71-2f2`): five sweep agents, at most three at once, each followed by a second reader who re-downloaded the key sources and checked every claim. Ten agents, all finished; about 1.9 million subagent tokens; about 47 minutes. Of 87 claims, 20 were confirmed, 61 corrected, 5 overstated, 1 not checked.
- **Refused or failed.** No web search was refused. Downloads failed for the WeBWorK documentation (connection reset; the source code was read instead), the Southampton eprint (an HTML page was returned), the Mathlib source archive (refused for this session; a git clone worked), and the full Verification Gap paper (a browser challenge).
