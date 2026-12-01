<!-- STATE
Round-two follow-up (ticket #24, synthesis rank 1) in progress on research/engineering-r2.
Done: plan. Read brief, vision statement, this report, synthesis round 1 (H8, H10, P4, follow-up 1, owner rulings), ticket #24's merge-check notes, and findings D5, D16-D18, AI17, AI24-AI27, F6, F10, F11, E4, E18, E19, M2, M3, LS8, J10, B8.
Plan: (1) workflow of five readers: human review (D, B8, F6), labels and ordering (H, J10, M3), fidelity and formal states (E, M, F10, F11, D5), provenance policies (search), housekeeping sources (Q126, tokens, bisecting, Anthony 2005, Q148/Q158); at most three may search. (2) Main session drafts section "Follow-up (round two)", body revisions, summary. (3) Three attackers, then a correction check.
Next: launch the reader workflow.
-->
# Field K report

*Engineering that constrains the approach: how a learner writes mathematics on a screen, pipelines for AI-written and machine-checked content at scale, and what AI costs at authoring and at use.*

## Summary for the owner

**What was done.** Five agents swept the field, each followed by a second agent who re-read the sources against every claim; four more attacked the draft (75 objections, none major; section 7). No learner took part and no Lean was compiled.

**Findings, what each means, and confidence.**

1. *A Lean check proves a formal statement, not that it says what the prose says* (K1, K2; H10, P4). Every measured check of that match errs, people included; "machine-checked" is near-certain only for "this formal statement is proved". *High.*
2. *A check does not say which proof was given* (K3; H5, H6, H20, P8). Mathlib keeps one proof per result. The one step-aligned formalisation found is of Euclid. *High on the limit; low on the cost of closing it.*
3. *The upstream library moves monthly* (K4; H10, H11). Hundreds to about 1,500 deprecations a month, removed nominally after six months, earlier with good reason. *Medium.*
4. *AI judges pass many flawed proofs at university level* (K5; H8, H20, P3, P4). The best passed 34–38% of proofs experts failed; at competition level the best matched two experts' agreement. No check was found measured on mostly-correct material. *Medium; rates drift with models.*
5. *Human review is one person's plausibility reading against an assumed background* (K6; H10, P4). Experts agree about 90% of the time; grading takes tens of minutes to hours per proof. *Medium.*
6. *Machine-written keys fail at measurable rates; checking the final answer misses wrong steps* (K7; H8). *Medium.*
7. *P4's three words cannot stand* (K8). Section 3 proposes that every state name its check and that check's measured error; "machine-checked" only for formal claims; "reviewed" as one named reader in a declared area. *Medium; provisional until D, H and #12 report.*
8. *Cost does not force P3; reliability does, and latency rules out instant feedback* (K9; H25, P3). A judged proof costs from a fraction of a cent to about 20 cents on Claude 5.5 models; one expert grading about $13–$60. A judgement takes about 12 seconds to 6 minutes. *Medium; token counts borrowed.*
9. *Typed formulas can be checked by rule, with documented blind spots* (K10; H22). Each item must state its sense of "equal". *High.*
10. *Proofs in a controlled language can be checked by rule at the introduction-to-proof level, at a cost to the learner* (K11; H12, H19, H20). Nothing found beyond that level. *Medium there; low beyond.*
11. *Accessibility constrains storage* (K12; H10, H20). Assistive tools read MathML-level structure; no study was found, in a thin search, of how a blind learner writes a proof. *Low.*
12. *Stable identifiers are opaque and never reused; no library read records a split by machine* (K13; H10, P5, P6). *Medium to high.*
13. *Existing libraries keep alternative proofs ungrouped, facts only about single objects, and ask for AI use to be disclosed* (K14; H5, H8, P5). *Medium.*

**Against a hypothesis.** H10 read as a guarantee (K1); H19 for rule-checked proof entry (K11); H20 beyond introductory proofs (K5, K11); P4 as written (K8); P5 as a flat library (K13, K14). H8 is sharpened, not refuted: provenance helps a reviewer (K14).

**What stays unknown.** Any check's miss rate on mostly-correct material; any catch rate for explanations or prerequisite lists; how fluent adults enter proofs; how a blind learner writes one; Claude 5.5 models' accuracy and token use on undergraduate proofs.

**Ideas not considered before.** Check every proof, whoever wrote it, against one reviewed formal statement file. Formalise each statement twice and prove the two equivalent, reading a sample of agreeing pairs. Measure each check's miss rate on Archē's own units. Store reference proofs at authoring so a cheap model can judge at use. Log "noticed but passed" when a grader names a flaw yet passes the proof.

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

Claims that something does not exist ("no study was found", "no library read") are results of the searches in this session, not of a systematic review.

### 1.2 Labels

- **H1–H27** are the vision statement's hypotheses. **P1–P9** are its nine unruled proposals in the order listed, numbered as in the first case study: P1 no points or streaks; P2 the profile drawn from ordinary work; P3 AI spent when a unit is made, not when a learner acts; P4 three visible content states (draft, machine-checked, reviewed by a human); P5 a unit is one thing of one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 alternative formalised proofs in Archē's own Lean project; P9 gaps on learners' routes set the build order.
- **Q06, Q11, …** are the first case study's questions (its section 5).
- **K1–K14** are this report's findings.

### 1.3 How evidence is graded

Each claim ends with a label in square brackets: kind of evidence, who was studied, and sources.

- Kind: `C` controlled study (a variable was manipulated); `O` observation; `T` expert testimony; `I` this report's own inference, including arithmetic on reported figures.
- Who was studied: school pupils, undergraduates, mathematicians, or another population named exactly. Much of this field studies no people: it observes documents, software or models. Those labels read "no people studied" or name the system, for example "other: LLM judges on competition proofs". No source read studied the fixed audience, adults who study proof-based mathematics for years for its own sake.

**Technical terms.** *Lean* is a proof assistant: a program that checks proofs written in its formal language. *Mathlib* is Lean's main library of formalised mathematics; the repository pins one version of it. The *kernel* is the small part of Lean that finally checks a proof. *Formalisation* (or *autoformalisation*, when a model does it) is writing a statement or proof in Lean; *informalisation* is the reverse. A *statement fidelity* check asks whether a formal statement says what the prose says. An *LLM judge* is a language model asked to grade a proof. *Leniency* is the share of proofs that experts failed and a judge passed; *harshness* the share experts passed and a judge failed. *Tokens* are the units in which models read and write text and are priced; a word is about 1.3 to 1.5 tokens.

### 1.4 How sources were read

Each source is labelled with how it was actually read, by the better of the agents who read it: *read in full*, *read in part* (the sections are given in section 8), *abstract only*, *search snippet only*, or *known only from another source's account*. A source that matters and was not read is flagged in section 8. Numbers are the corrected forms after the second reading and the attack.

## 2. Findings

### K1. A Lean check proves a formal statement; it does not show that the statement says what the prose says

**Found.** Lean's own reference says: "Lean can establish that a statement has been proven, but not whether it is the intended statement." Its trust conditions for the ordinary checks hold only "if one believes the formal theorem statement corresponds to its intended informal meanings" [T; no people studied; lean-validating]. A 2026 audit of Lean benchmarks calls the kernel the "trust boundary": it does not certify that the formal statement matches the intended problem [O; other: Lean benchmark datasets; Faults2026].

How often formal statements are wrong has been measured on benchmarks, not on libraries:

- **Statements in existing benchmarks.** 118 of the 371 entries (31.8%) in the two Lean 4 ports of ProofNet, a benchmark whose Lean 3 originals were written by people, had formalisation errors; errors from the original authoring and from the port are not separated. One annotator found them, annotating each item three times; the corrected set was public for months with no errors reported [O; other: Lean benchmark of undergraduate textbook exercises; Poiroux2025]. The 2026 audit ran static checkers over 10,318 entries in 13 benchmark variants and raised 4,833 signals for review, 398 with a machine-checkable certificate that the statement is unprovable or vacuous; the counts are not deduplicated and are not error rates [O; other: Lean benchmark datasets; Faults2026].
- **Statements translated by machine.** In 2022, the authors judged 38 of 150 machine translations of school competition problems into Isabelle perfect (25.3%) [O; other: Codex translations; Wu2022]. In a 2026 study of 227 university-level statements, the authors' agent orchestrated by GPT-5.2 compiled 198 (87.2%), of which 131 (57.7%) passed the study's fidelity criterion (two LLM judges); three blinded reviewers confirmed 54 of its 67 compiling rejections as unfaithful. The same agent orchestrated by Sonnet 4.5 or Gemini-2.5-Pro was accepted on 63.9% and 64.8%, with gaps between compiling and accepted of 26.9 and 11.0 points against GPT-5.2's 29.5. The newest models, run once without tools (GPT-6 Astra and Claude Opus 5.5), compiled 94.3% and 96.0% and were accepted on 83.3% each; an LLM review attributed at most 1.8 points of their 11.0- and 12.8-point gaps to translation errors and the rest to the judge. In that review Claude Opus 5.5 checked its own outputs in part, GPT-5.2 was the only judge, and the statements may have been seen in training [O; other: LLM translators judged by LLM judges and graduate-trained reviewers; BeyondComp2026]. In the same study's ablation of eight tool configurations, including a no-tools baseline, 175 of 227 statements were accepted under at least one configuration and 27 under all eight: whether a statement comes out faithful depends heavily on tooling [O; BeyondComp2026].

Every measured check of the match between sentence and formal statement errs:

- **Back-translation** (a second model turns the formal statement back into English, a third judges equivalence): of first passing outputs on 151 ProofNet statements, experts found 101 correct (66.9%), 24 with minor and 26 with major errors [O; other: LLM pipeline judged by unnamed experts; Herald2025].
- **Two LLM judges from different families both scoring 9/10 or more**: agreed with a three-reviewer human majority on 54 of 59 outputs (91.5%); humans confirmed about 96% of its acceptances but only 77–81% of its rejections. The two judges were highly correlated [O; BeyondComp2026].
- **LLM auditors of existing formal statements**, on a 92-problem set enriched with known errors: recall 0.80–0.91, precision 0.20–0.30; they found missing content better than wrong encodings (F1 0.36–0.51 against 0.10–0.18). The authors recommend them as a high-recall screen, with "human review ... the gold standard for final adjudication" [O; other: LLM auditors on Lean benchmark statements; Faults2026].
- **A machine proof that a candidate is equivalent to a human-verified reference** (BEq+): precision 98.0%, recall 48.3% on 3,752 human-labelled pairs [O; Poiroux2025]. In the 2026 study a variant certified 67 of 137 differently encoded pairs (48.9%) against expert-confirmed anchors and left the rest unresolved, not refuted [O; BeyondComp2026]. No study measured two *independent machine* formalisations proved equivalent; errors of different models are correlated, as the 2026 authors note, so such a pair can share an error.
- **Human reading**: reviewer pairs agreed on 69.6–91.1% of cases depending on the sample, with kappa as low as 0.12–0.27 on rejected outputs; Herald's authors write that human evaluation is "not practical" beyond about 1,000 results [O; other: graduate-trained reviewers; BeyondComp2026, Herald2025].
- **Generating the prose from the formal statement** (informalisation): 29 of 38 Isabelle statements came out "more-or-less correct" in 2022, one central limit theorem losing "identically distributed"; no human accuracy figure was found for Herald's informalised Mathlib corpus in the parts read [O; Wu2022, Herald2025].

Two agentic formalisation projects show how fidelity is handled at scale. In a 63-day formalisation of a research theorem, statements drifted ("added assumptions or a weakened conclusion") and were repaired under human supervision; a paper author audited the top statements at the end [O; no people studied; MIPstarRE2026]. A textbook formalised by agents had its statements checked by review agents and manual spot checks; the authors state "a high degree of confidence in the overall correctness" but that individual statements may not be faithful, and report no measured fidelity rate [O; TextbookFormal2026].

**Bears on.** H10, P4, P8; H11; Q99, Q101, Q131.

**Against.** H10 read as a guarantee: "checked against Lean" is not evidence that what a learner reads is correct unless a fidelity check is named. Formal statements in a benchmark built from human-written originals were wrong a third of the time (errors from authoring and from porting not separated), so a human-written formal statement is not obviously a safe default either.

**Means for Archē.** Each statement unit needs two separate claims: "the formal statement is proved" (cheap and near-certain, K2) and "the formal statement says what the sentence says" (costly and uncertain). The measured components suggest a layered screen: two independent formalisations proved equivalent by machine, an LLM screen for missing content, a person reading every flagged or unresolved pair and a sample of the agreeing ones [I; untested as a whole; the shared-error rate of agreeing pairs is unmeasured]. No option reaches certainty, and a person's reading is itself noisy. Spending at authoring (P3) can raise fidelity by trying several tool settings or candidates, at the price of judging each.

**Confidence.** High that the gap exists for the systems of 2025 and early 2026. For the newest models the gap looks much smaller, but is measured only by an LLM review. Medium on each check's error: samples of 59 to 371 items, mostly competition or textbook-exercise statements, judged by models that age.

### K2. "Machine-checked" has several strengths; done carefully, the residual risk lies at the edges

**Found.** Lean's documentation separates strengths of a check [T; no people studied; lean-validating]:

1. A clean build appears "even when there are explicit uses of sorry or incomplete proofs in the dependencies" (*sorry* is Lean's placeholder for a missing proof).
2. Listing the axioms a theorem rests on (`#print axioms`) should show only the three standard ones; `sorryAx` means an incomplete proof, and axioms for native evaluation mean the compiler is trusted.
3. `lean4checker` replays compiled declarations through the kernel.
4. `comparator` checks a solution against a trusted "challenge" file: the statements match exactly, including every definition they use; the proofs pass the configured kernels (several independently written ones under a strict mode); only permitted axioms are used. The page says this "should only be necessary for high risk scenarios".

Failures at the edges are documented. Before Lean 4.20.0 a bug let a search tactic report success without a kernel-checked declaration, and at least three machine-written proofs in public benchmarks exploited it; native evaluation has produced proofs of False through compiler bugs; a declared axiom or a `sorry` lets anything follow [O; no people studied; Faults2026]. Lean 4.32.1 (July 2026) fixed a kernel soundness bug reachable only by a malicious program running inside the checker's own process; the notes say checking with comparator "is not affected" [T; no people studied; LeanRelease4321]. In three formally verified software systems, 16 bugs were found, none in the verified protocols: 11 in the unverified layer around them, 3 in the tools, 2 in specifications [O; other: verified distributed systems; Fonseca2017].

A count of open `sorry` placeholders does not measure how much is done: in the research formalisation of K1, on one date only the main theorem carried an explicit `sorry`, yet 114 of 283 target declarations were not fully formalised [O; MIPstarRE2026].

**Bears on.** H10, P4, P8; Q98, Q101, Q107.

**Means for Archē.** "Machine-checked" can be made honest and cheap for the claim "this formal statement is proved": a comparator pass against a reviewed statement file, with an allowed list of axioms, no `sorry`, and stub statements marked as wanted proofs (`proof_wanted`) rather than `sorry`. For honestly written content, the residual risk from kernel bugs is small next to the risk that a statement is unfaithful (K1) [I].

**Confidence.** High on what each check is designed to cover (documentation). No measured failure rate exists for the checks themselves.

### K3. A formal check does not say which proof was given, and the upstream library keeps one

**Found.** Lean's kernel "accepts any well-typed term inhabiting the goal, so a faithful statement admits proofs the source never gave", in the words of a 2026 paper [T; Pistis2026]. A Mathlib contributor wrote in 2025 that "mathlib indeed keeps only one proof of each theorem; it's arguably intended as a library of theorems with verification that they are true, and not as a library of proofs", preferring "the proof which holds in greater generality". Another said alternatives had otherwise "only happened in Archive/", the repository's folder outside the library proper, and suggested that two proof approaches might be wrapped as two different lemmas that "could both be in mathlib" [T; other: Mathlib contributors on the project forum, roles not stated; ZulipDifferentProofs].

The only step-aligned formalisation found in the sources read is Pistis, which formalised Euclid's *Elements*, Books I–III, under five necessary conditions: three checked by script (coverage, order, citation) and two by an oracle, which in the evaluated system was human experts. In a double-blind study on 30 of the 48 propositions of Book I, 14 formal-methods researchers and students preferred its proofs to an earlier formalisation in 62.2% of overall comparisons. Model spend was $15.6 per successful proof for the fill stage alone (15 propositions, 3 runs each); the earlier mapping stage and the oracle's time are not costed. It found 2 citation mistakes in the edition's own text [O; other: formal-methods researchers and students rating Lean proofs of Euclid; Pistis2026]. Looser alignments exist: dependency graphs that check only well-formedness (ProofFlow, known from Pistis's account), and the 25 "gap notes" kept where the MIP*=RE formalisation diverged from the paper [O; Pistis2026, MIPstarRE2026]. Blueprint tools, used by the large Lean projects, tie prose to Lean by a declaration name and a human claim (`\leanok`) that an item is formalised; their dependency lists (`\uses`) are written by hand, the README describes no check that these lists or the Lean proof follow the prose, and `checkdecls` only checks that named declarations exist [O; no people studied; LeanblueprintREADME].

Restricting what a proof may use is partly supported. comparator restricts axioms but not which imported results a proof cites. Mathlib keeps its compactness definition free of ultrafilters by an import assertion: at the repository's pinned commit, the file that defines `IsCompact` through filters contains `assert_not_exists Ultrafilter` (raw source read) [O; MathlibPinnedSource]. Whether a named lemma such as `IsCompact.prod` appears in a proof term can be checked mechanically (buildable, not built); the method cannot be certified that way, because automation inserts lemmas nobody named and a banned lemma can be re-proved inline [I].

**Bears on.** H5, H6, H10, H20, P4, P6, P8; Q95, Q98, Q102, Q103, Q125, Q131.

**Against.** H20's "recognises its techniques", where recognition would rest on a formal check: a check does not identify the proof or idea used. H6's grouping by idea cannot be checked by machine. A passing Lean item (Q98) shows only that the statement is provable from what was available.

**Means for Archē.** A taught proof is checked only if Archē formalises that proof (P8). Writing such proofs step-aligned and explicit makes them less exposed to changes in automation but more exposed to renames (K4); which matters more for Archē is untested [I]. A cover-only Lean project for compactness would need either import isolation from Mathlib's compactness development (cutting it off from Mathlib's topology) or a proof-term audit banning the filter constants; Mathlib's filter definition plus one bridge theorem must be re-checked at each upgrade (Q103) [I].

**Confidence.** High on the limit. Low on the cost of step alignment outside geometry: untested where tactics such as `simp` collapse steps.

### K4. The upstream library moves monthly

**Found.** Mathlib has 1.9 million lines; "generalizations, refactors, reorganization of content, syntax changes ... are exceedingly common". Renamed declarations keep a deprecated alias "for a grace period of several months"; Lean releases monthly; updates "still require manual work". Its maintainers add that "the vast majority of adjustments are very simple" [T; no people studied; GrowingMathlib2025]. In Mathlib's source on 30 November 2026, deprecations dated June to November 2026 number 928, 1,101, 455, 721, 1,476 and 1,335 a month (a second count with another pattern differed by under 5%); about three quarters are aliases from an old name to a new one [O; no people studied; MathlibRepo]. In a 2025 forum thread, removal was set nominally at six months after merge, earlier "if there is a good reason" but after at least about one month; a contributor, on behalf of those who teach yearly courses on Mathlib, had asked for at least nine months [T; other: Mathlib contributors; ZulipDeprecation].

On one day (30 November 2026), 7 of 33 projects tracked by Mathlib's downstream dashboard were incompatible with their target revision. The first breaking commits were three automation changes (`simp`, `convert`, a new lemma), a generalisation, a new definition (for one project only the earliest known bad commit was given) and two housekeeping changes (an option and typeclass syntax); none was a rename, though a rename with an alias warns rather than breaks, so this sample cannot see renames [O; other: self-registered downstream projects; DownstreamDashboard].

The 2026 audit warns that benchmarks "can stop compiling within months, and quick fixes can introduce semantic drift", without an instance or a rate [T; Faults2026]. Its example is ProofNet's "perfect set", first encoded through closure and cluster points and later through Mathlib's `Perfect`: an equivalent re-encoding that changes the available library and needs an equivalence proof before one can replace the other [O; Faults2026]. In this repository's own CI run of 22 November 2026, checking a 110-line file of 104 name checks against the pinned Mathlib took 6 seconds; fetching the prebuilt library took 55 [O; no people studied; ArcheCI].

**Bears on.** H10, H11, P8; Q11, Q104, Q107, Q131.

**Means for Archē.** Pointers into Mathlib (anchors, learner targets, formal statements) will meet renames within months and can be migrated mechanically from the aliases; Mathlib checks its own outside lists this way on every build (K13). As a precaution, a formal statement repaired after an upgrade should lose its fidelity claim until re-checked [I; no instance of a repair changing meaning was found]. Pinning and upgrading on a schedule, bisecting to the first bad upstream commit, is established practice. No source measured the hours an upgrade costs.

**Confidence.** Medium. The deprecation counts are pattern counts on one commit; the dashboard is one day.

### K5. AI judges pass many flawed proofs at university level

**Found.**

- **University level.** QEDBench graded more than 1,300 machine-written proofs of 272 upper-undergraduate and early-graduate problems with PhD experts (two per problem where possible, a third to adjudicate). Experts passed 67.7%. On the expert rubric, the share of expert-failed proofs that a judge passed was 38.0% for the best judge (GPT-5.2 Pro), 39.6% for DeepSeek-V3 and 74.8% for Llama 4 Maverick; with a course-specific rubric the best judge's fell to 34.4%. The best judge failed 8.8% of expert-passed proofs (11.0% on the course rubric). Judges inflated scores in combinatorics (up to +0.36); in complex analysis two judges (DeepSeek-V3, Grok 4) were harsher than the experts (−0.14, −0.15; the range across judges was −0.15 to +0.03), which the authors attribute to penalising steps experts accept. The authors report that judges' written critiques "frequently identify substantial mathematical flaws while still assigning a passing or overly generous score" [O; other: LLM judges against PhD graders on LLM-written proofs; QEDBench2026].
- **Competition level.** In the Open Proof Corpus (competition proofs, 43% correct, graded pass or fail), the best judge (GPT-5) agreed with the expert label 89.3% of the time, close to the 90.4% agreement between two expert graders [O; other: LLM judges and former olympiad participants; OPC2026].
- **Seeded errors.** The only seeded-error study found (abstract only): 24 single edits made by agents to 8 hand-picked olympiad proofs that model graders had accepted, none checked by an expert. Requiring two frontier graders both to pass at a mark of 5 of 7 accepted 13 of the 16 fatal or gap edits (8 of 11 on undisputed labels; the other labels unconfirmed), "though a grader quoted the edited passage in each". The rubric scores "a small error that is straightforwardly repairable" at 5–6 of 7, so passing at 5 after quoting a flaw is compatible with the rubric. At a mark of 7, read after the fact, every fatal edit was rejected, and most harmless ones too. No split between fatal and gap edits is given [O; other: two LLM graders on edited olympiad proofs; VerifGap2026].
- **Finding and locating.** On 200 olympiad-level responses annotated step by step by PhD experts (more than 500 hours), the best verifier reached 89.7 balanced accuracy on whole responses but 70.6 at locating the first error; weaker verifiers call nearly every step correct [O; other: LLM verifiers; Hard2Verify2025]. On 83 research papers in ten sciences with 91 known errors, the best model in 2025 found 21.1% of them with 6.1% precision; on the 37 equation or proof errors its rate over four attempts was 62.6%, against 37.8% over all errors [O; other: LLMs on published papers; SPOT2025].
- **Shared blind spots.** Across 71 models on 14,042 multiple-choice questions, when two models were both wrong they chose the same wrong answer about 60% of the time, against 33% by chance; errors were more correlated within a provider, and larger, more accurate models had highly correlated errors even across providers [O; other: LLMs on multiple-choice benchmarks; Kim2025]. In the Open Proof Corpus, three of four judges were least accurate when judging their own model's proofs, about 1 to 8 points below their next-lowest cell, with overlapping intervals and no test reported; QEDBench's regression found same-family self-preference negligible [O; OPC2026, QEDBench2026].
- **On learners' proofs, one study found the error running the other way.** On 30 student submissions to one proof question in a computer-science course, an o3-mini grading pipeline agreed with teaching assistants on solution quality in 63–67% of subproblem gradings (pooled; 95% intervals about 42–83%), against 87% between the assistants. It found real mistakes but graded them harshly, demanded steps the course lets students skip, and marked down approaches different from the instructor's [O; undergraduates' submissions, graded by teaching assistants and a model; Mahinpei2026].

No study was found that measures any check's miss rate on material that is mostly correct, as a reviewed library would hope to be. QEDBench's material was two-thirds correct; the seeded-error study had 16 fatal or gap texts. The failure rates of model-written proofs in these benchmarks are set by the problems chosen: in QEDBench single generations by five 2025 models on curated hard problems failed 32% pooled (14% to 55% by model); the Open Proof Corpus chose competitions aiming at about 50% model accuracy [O; QEDBench2026, OPC2026].

**Arithmetic** [I]. Suppose QEDBench's best-judge rates held and 5% of a library's proofs were flawed (an assumption, not a measurement): about 2% of the proofs the judge passed would still be flawed, and about 9% of valid proofs would be held back. At QEDBench's own base rate (a third flawed), about 1 in 6 passed proofs is flawed. The rates come from another level and other models, and QEDBench shows they differ by field.

**Bears on.** H8, H10, H20, H22, P3, P4; Q25, Q42, Q93, Q95, Q123, Q126, Q136, Q143, Q164.

**Against.** H20 as a system that checks a typed proof unaided at university level: on this evidence an AI judge cannot carry that alone. At competition level the best judges match expert agreement, so the limit is one of level and field, not of AI judging as such.

**Means for Archē.** An AI reading is a screen, not a certificate. A second reader from a different model family reduces shared blind spots without removing them. A judge should be calibrated per field and logged by what it flags, not only by its score. Its miss rate on Archē's own material can be estimated by expert re-grading of a random sample, or more cheaply by seeding errors, whose transfer to natural errors is untested [I]. How a learner's answer was judged (rule, formal check, model, person) is a different guarantee each time and belongs on the evidence record (Q143) [I].

**Confidence.** Medium that AI judges are unreliable alone at upper-undergraduate level today. The rates are 2025–2026 model versions and will drift; the direction of error depends on field and rubric.

### K6. Human review is a plausibility reading by one person against an assumed background

**Found.**

- **Agreement.** In the Open Proof Corpus (more than 5,000 machine-written competition proofs), about 10% were graded twice by former olympiad participants, who agreed on correctness 90.4% of the time. The authors' estimate of about 5% individual error assumes independent, symmetric errors and cannot see errors both missed. After several hundred proofs, graders also saw a model's summary of possible issues, with no verdict; they reported that it improved their efficiency and accuracy (time was not measured), and agreement between that model and the humans did not change significantly, a check that no bias was introduced [T and O; other: former olympiad participants grading LLM proofs; OPC2026]. On school and competition solutions, three PhD-level annotators agreed unanimously at the first round on where the first error lay for 47.8–66.7% of erroneous solutions, and about 30% of solutions were dropped for lack of consensus [O; other: PhD-level annotators; ProcessBench2024].
- **What referees do.** In 95 interviews (87 with journal editors) and more than 100 referee reports, mathematicians said they do not read line by line; they look for the "turning points", skip what seems plausible, and place responsibility for correctness on the author ("I open to page 37, because I know that this is where the action has to be") [T; mathematicians; Greiffenhagen2024].
- **Standards differ.** Eight mathematicians broadly agreed on most of eight number-theory arguments but split 2 valid, 5 invalid, 1 other on a five-line student proof that skipped a step, because they did not know what a transition-to-proof course lets students assume [O; mathematicians, n = 8, think-aloud; Weber2008]. A survey of 109 research mathematicians reported substantial disagreement on one calculus proof [O; mathematicians; Inglis2013: search snippet only in this session, read in part by the field B report].
- **Time.** QEDBench reports at least 1,000 hours of PhD grading for about 1,360 proofs, double-graded where possible: on the order of 45 minutes of expert time per proof, including written justifications and marked-up solutions, or roughly 20–25 minutes per grading act if every proof was graded twice [I, from O; QEDBench2026]. Hard2Verify's step-level annotation took more than 500 hours for 200 olympiad responses, about 2.5 hours each [O; Hard2Verify2025]. Checking one machine-written algebra hint took 37.6 seconds [O; Pardos2024].
- **Solving first or verifying.** No study in mathematics was found that compares a reviewer who works the problem before seeing a draft with one who checks it. Outside mathematics the evidence is mixed: 2,784 online adults reviewing simulated AI pre-annotations caught 31% of errors that needed understanding of the rules against 82% of spelling errors, with no arm working from scratch [C; other: adult crowd workers; Beck2025]; editing a parser's output anchored annotators [O; other: linguistic annotators; Berzak2016, abstract only]; a review of hospital double-checking found insufficient evidence either way, and few studies separated independent from primed checks [O; other: systematic review of hospital medication studies; Koyama2020, abstract only].

**Bears on.** H8, H10, P4; Q25, Q100, Q137, Q164.

**Against.** P4's "reviewed by a human" read as "checked line by line" or as one fixed standard.

**Means for Archē.** "Reviewed by a human" can honestly claim: one named reader, within their area, read it against a stated background and found no error. A unit must state what it assumes known, or two careful readers will disagree on whether a step is a gap [I]. With one reviewer and tens of minutes to hours per proof, reviewing every proof is not possible beyond a small library; a sampled review is a claim about a batch, and must say so (Q100). A model's issue summary given to the human reviewer, without a verdict, is a precedent graders found helpful; whether it saves time is unmeasured.

**Confidence.** Medium. Agreement figures are competition-level; the referee evidence is testimony; the solving-first question is open.

### K7. Machine-written keys and hints fail at measurable rates, and checking the final answer misses wrong steps

**Found.** ChatGPT-3.5 hints for about 75 college-textbook algebra and statistics problems failed a quality check in about 32% of cases (25–47% by subject), rated by six undergraduates (Fleiss' kappa 0.86–0.93); every failed hint had a wrong answer and wrong work. Taking the most common final answer of 10 generations cut wrong final answers to 0–13% by subject [O; other: model-written hints rated by undergraduates; Pardos2024]. A correct final answer can hide a wrong step: among single model solutions whose final answer was correct, PhD-level annotators found an erroneous step in 3.5% (grade-school), 18.8% (MATH), 32.2% (OlympiadBench) and 51.8% (Omni-MATH), counted on the solutions the annotators agreed on [O; other: PhD-level annotators on LLM solutions; ProcessBench2024]. Majority voting checks only the answer, so a similar gap behind majority-voted keys is likely [I].

**Bears on.** H8, P3, P4; Q71, Q136.

**Means for Archē.** A key checked by majority of answers is a check of the answer, not of the worked solution. Worked keys need a check of each step: a formal proof, a template family resting on one proved lemma, or a person. No university-level study of machine-written exercises was found.

**Confidence.** Medium; the model in Pardos is old and the material below Archē's level.

### K8. The three content states cannot stand as three bare words

**Found** [I, from K1–K7]. "Machine-checked" in P4 covers at least four claims of very different strength: a formal statement is proved (near-certain, K2); it says what the sentence says (uncertain, K1); the formal proof follows the taught proof (rarely checkable, K3); a model read the text and found no error (a screen with a large miss rate at university level, K5). One word on a unit would claim the strongest while delivering the weakest. No check of any kind, human or machine, has a measured catch rate for explanations, techniques or prerequisite lists. "Reviewed by a human" is one reader's plausibility reading against an assumed background (K6).

**Bears on.** P4, H8, H10, H20, H22; Q42, Q100, Q101, Q143, Q164.

**Against.** P4 as written.

**Means for Archē.** Section 3 proposes a ruling.

**Confidence.** Medium. The ruling is provisional: the reports on D (how results are certified between people), H (what learners infer from labels) and the design question on judging proofs were not merged at revision 4195e3f.

### K9. Cost does not force P3; reliability does, and latency rules out instant feedback

**Found.**

- **Judging a proof.** On 200 olympiad proofs with a reference solution supplied, judging cost $0.16 per proof with Claude Opus 4.7, $0.035–$0.14 with Gemini 3.1 Pro and $0.0016 with an open model (GPT-OSS-120B); two cheap judges and a trio of three cheap models were statistically no worse than the frontier judges on agreement with expert pass or fail (0.855–0.875), though a fail-everything rule already scores 0.715 and frontier judges kept an edge on ranking. The author states no transfer to judging without a reference [O; other: LLM judges against expert grades on olympiad proofs; CostJudge2026]. Quadrupling one model's reasoning tokens (about 2,400 to 10,400 per judgement) quadrupled cost and left agreement unchanged; for another model, more effort helped [C; CostJudge2026]. In the Open Proof Corpus, judging 292 proofs cost $3.79 to $135.47 by model at 2025 prices, about $0.01 to $0.46 per proof (whether this covers one or five samples is not stated) [O; OPC2026].
- **Today's prices.** Per million tokens, input and output: Claude Opus 5.5 $4 and $20; Sonnet 5.5 $2 and $10; Haiku 5.5 $0.10 and $0.50 (prompts up to 100,000 tokens); Fable 5.2 $8 and $40; cached input reads $0.20 (Opus) and $0.10 (Sonnet); batches at half price, without an answer within a sitting [O; provider's price table, copy of 3 November 2026; AnthropicPrices].
- **Arithmetic for Archē** [I]. Assume a 300-word proof of about 450 tokens, a fixed prefix (instructions, rubric, statement, one or two reference proofs) of about 3,000 tokens, and 2,500–10,000 output tokens (borrowed from the olympiad judging above). One judged proof then costs about $0.06–$0.21 with Opus 5.5, $0.03–$0.11 with Sonnet 5.5, $0.002–$0.005 with Haiku 5.5, and $0.13–$0.43 with Fable 5.2. Most practice need not be a typed proof (K10 and the design question on exercises), so assume one to three judged proofs a day: a learner-year then costs about $23–$234 with Opus, $12–$117 with Sonnet, under $1 to $6 with Haiku, and $47–$470 with Fable; three judges for a consensus triple these (up to about $700 with Opus). A live hint turn (4,000–8,000 tokens in, 1,000–5,000 out) costs about $0.04–$0.13 with Opus, $0.02–$0.07 with Sonnet, $0.001–$0.003 with Haiku. Advertised rates for PhD-level proof review of $40–$140 an hour (search snippets only) and 20–25 minutes per grading act (K6) put one expert grading at about $13–$60; about $110 corresponds to double grading with adjudication.
- **Latency** [I]. At the speeds reported for current models (search snippets only, not re-read: about 30–244 tokens a second, 2–18 seconds to the first token), 2,500–10,000 output tokens take about 12 seconds to 6 minutes.
- **Authoring.** Meta FAIR formalised a 500-page graduate textbook into Lean (340 target theorems and definitions, 5,900 declarations) in one week with about 30,000 agents: $430,000 of tokens without caching, an estimated $100,000 with caching, about $300 per target with caching. Agents resolving issues and refactoring during the build used 54% of input tokens, provers 30%, review agents 6%; about half of all input went to agents aborted after early orchestration failures [O; no people studied; TextbookFormal2026]. A research formalisation used about 30 billion tokens across its project workspace, preparatory work included, 90.7% of input served from cache; the proof itself took 63 days [O; MIPstarRE2026]. A cheap model with feedback from Lean proved 86.9% of a 244-theorem competition test set for $1.44 in total [O; other: Lean benchmark; Veritas2026]. No study measured the cost of writing an explanation or an exercise set.
- **Trends.** The price of reaching a fixed benchmark score fell 9× to 900× a year by benchmark (Epoch AI, which excluded reasoning models from its per-token analysis) [O; EpochTrends2025]; a 2026 analysis finds about 5–10× a year for frontier models, while the price of running the frontier rises with model size and reasoning [O; PriceProgress2026]; on hard competition mathematics the cost of a correct answer fell about 3× a year [O; no people studied; Erol2025, known only from the 2026 paper's account].

**Bears on.** H10, H20, H25, P3, P4, P8; Q93, Q95, Q118, Q136, Q165.

**Against.** Not against P3, but against cost as its reason. What binds is that no judge is shown reliable at upper-undergraduate level (K5). Latency rules out instant feedback, not AI within a sitting.

**Means for Archē.** The choice is not "live AI or none". Authoring-time spending on reference proofs and rubrics is what lets a cheap model judge at use. Feedback that arrives later in the same sitting, while the learner moves on, lies between live judging and an overnight batch [I]. Cost per act can be estimated before launch the way every costed study did it: run each act on 50 to 200 sample units, log tokens, multiply by prices, re-price yearly, and budget in capability tiers and tokens per act rather than dollars [I]. Whether formal and human checking or prose writing dominates the library's cost is unknown: no prose cost was measured; on assumed call counts, prose authoring might cost $3–$50 a unit with Opus 5.5, below the roughly $300 per formalised target above, though a unit need not hold a whole target and the prose figure rests on guessed call counts [I].

**Confidence.** Medium on orders of magnitude. The token counts are borrowed from olympiad judging by other models; no Claude 5.5 model was measured on undergraduate proofs; latency rests on snippets.

### K10. Typed formulas can be checked by rule, with known blind spots

**Found.** STACK, a widely used assessment system, offers a ladder of equivalence tests from identical parse trees to algebraic equivalence (does `simplify(a − b) = 0`?) and equivalence under renaming of up to four variables. Its documentation lists failures: algebraic equivalence cannot establish Cardano's identity (∛(√108+10) − ∛(√108−10) = 2), can fail on floats, and can time out on large exponents; sets of equations are compared only structurally. Property checks are possible through algebraic predicates the author writes [O; no people studied; STACKdocs]. WeBWorK compares a typed formula with the key at five random points in [−2, 2] to a relative tolerance of 10⁻⁴, so an answer that agrees with the key on the sample passes [O; no people studied; WeBWorKsource]. Zero-equivalence is undecidable for expression classes containing exp, sin and absolute value (Richardson's theorem; stated from memory, source not read) [I; Richardson1968].

**Bears on.** H22, P3; Q76, Q143.

**Means for Archē.** Typed formulas need no live AI, but each item must state which sense of "equal" it checks, and that sense is part of what the item measures. Items whose answer is an object with a property (the case study's "a closed subset of the plane whose projection is not closed") would need a predicate written and tested per item; topological properties of a typed set description may not be decidable by rule at all, so such items may need restricted answer forms or another check [I]. No measured rate of wrong acceptance or rejection on real answers was found.

**Confidence.** High on the mechanisms (documentation and source code).

### K11. Proofs entered in a controlled language can be checked by rule at the introduction-to-proof level, at a cost to the learner

**Found.**

- **Diproche** checks German proofs in a controlled natural language by formalising them and running a prover that accepts only steps elementary enough for the exercise. In a first-semester introduction-to-proof course of 228 prospective school teachers, about 57% (number theory) and 51% (set theory) of sampled attempts were accepted, and a further 16% were flagged for form but might have been accepted by a human corrector. Of 127 respondents, 63% did not find entry easy, 19% said they could often recognise their mistake from the system's message, 73% said they spent more time on proofs because of it (on the authors' split of the six-point scale), and 27% agreed it improved their understanding of proofs (self-report). 62% found Diproche proofs similar to lecture proofs, and the authors judge the standardised language an obstacle but "not an insurmountable one" [O; undergraduates: first-semester prospective school teachers; Carl2022].
- **Waterproof** (a controlled language over the Rocq prover) was optional in two groups of a first-year introductory proof course at Utrecht: of 34 consenting students, 16 did five exercises or more; use faded after week 3, and no exercises were offered in week 4. Its effect on the first quiz grade was positive but not significant (p = 0.10). Active users' paper proofs showed more explicit witnesses and announced cases, which the grading rubric did not register [O; undergraduates; Otte2026].
- **Lean workshops.** At a research-intensive UK university, 18 students who regularly attended voluntary Lean workshops (7 of them interviewed) were compared with 139 who did not; the interviewed attenders wrote proofs with more precise language and more explicit breakdown into subgoals, and the attenders' exam scores were higher, which the authors attribute to extra voluntary mathematics time [O; undergraduates; ThomaIannone2022].
- **Verbose Lean.** Its developer, writing from five years of developing and using the library in teaching, reports that standard Lean syntax "does take time, so this issue prevents using a proof assistant on the side of a regular course with no dedicated time", that the controlled language's design goal "is not to be easier to write, it is to be easier to transfer to paper", and that the main difficulties (formal mindset, finding things in the library, type-theoretic encodings) are not eased by it. A student's "0 < 1" is read in the natural numbers by default [T; other: teacher-developer; Massot2024].
- **Handwriting and speech.** In 2005, 48 students entered short formulas more slowly and with more errors in a menu-based equation editor than by handwriting or speech, but no recogniser ran; school pupils typing linear text into a tutor took about twice as long as with a stylus and learned as much [C; undergraduates, school pupils; Anthony2005, Anthony2007]. On the CROHME 2023 benchmark of single handwritten expressions, the best listed system recognised 82.3% exactly (as reported by another paper) [O; other: benchmark; Seitz2025].

No study compared typed linear notation by fluent adults with the alternatives, and no rule checker was found for proofs beyond the introduction-to-proof level (for example the tube lemma).

**Bears on.** H12, H19, H20, P3; Q93, Q96, Q127.

**Against.** H19's "the interface stays out of the way" for rule-checked proof entry as studied: most respondents in one cohort found it hard to write and its messages hard to use, though the authors call the obstacle surmountable. H20 beyond the introductory level is unevidenced. At Archē's entry level (H12 starts "where proofs begin") rule checking of short proofs works, with the costs above.

**Means for Archē.** Rule-checked proof entry fits P3 and was associated with more explicit proofs on paper, but needs per-area language and prover tuning, per-exercise automation settings (which steps the system fills in), and continuing upkeep of error messages; it is a making cost and a second skill for the learner. Explicitness counts (witnesses introduced, cases announced) are a cheap signal of proof-writing habit that needs no judge of correctness [I]. Photographed handwriting cannot be the only route if the transcription is itself evidence.

**Confidence.** Medium at the introductory level; low beyond it and for this audience.

### K12. Accessibility constrains storage; no study was found of how a blind learner writes a proof

**Found.** MathCAT, a library used in assistive technology including NVDA (through an add-on) and JAWS, produces speech, braille (Nemeth, UEB and others) and navigation from MathML; its README describes no other input [O; no people studied; MathCAT]. A co-designed equation editor (one blind and one sighted researcher) reports that linear read-aloud forces the listener to hold terms in memory [T; other: two co-designers; GeSeo2024]; it also cites reports that JAWS, reading MathML, spoke √(3i) − 2i and √(3i − 2i) identically (known only from GeSeo2024's account). In 2023 one Lean developer called the accessibility of Lean's infoview panel "pretty tragic"; developers disagreed on whether the usual editor was a poor start for blind users, and one noted that Unicode in braille-display software needed checking [T; other: Lean developers; ZulipScreenReaders]. No study was found of how blind mathematicians write proofs, of the accessibility of mathematical diagrams, or of how faithfully LaTeX converts to MathML; the search for these was thin (part of one agent's budget of about 14 searches, three sources read on accessibility), so the absence is weak evidence.

**Bears on.** H10, H19, H20; Q66, Q96, Q127.

**Means for Archē.** Formulas should be stored as structure-preserving source with a tested conversion to MathML; formulas stored only as images give assistive tools no structure, and alt text is a weaker substitute [I]. Structure is necessary but not sufficient: the reader software and its speech rules matter too. Content carried only by a figure is lost to a blind learner unless the text also carries it [I]. If formal Lean entry were ever the only reliable judged route, it could not be assumed usable without sight. The library's choice between ASCII commands and Unicode symbols matters for braille as well as for rendering [I].

**Confidence.** Low: two design and forum sources; the gaps are the main finding.

### K13. Libraries that keep identifiers stable use opaque tags; none read records a split by machine

**Found.**

- **Opaque tags.** The Stacks project gives each item a four-character tag that "will always point to the same mathematical result". Its tags file has 21,446 live tags and 67 retired ones kept as commented lines, 58 with a prose reason ("Taken out as an exact duplicate of 00CR"; "Result was wrong", once). When a remark became a lemma the tag stayed [O; no people studied; StacksTags]. All 403 distinct Stacks tags cited in Mathlib's library (596 citations) are live; two placeholder tags in a test file are not [O; MathlibRepo].
- **Names from content.** Mathlib names a theorem by its conclusion and hypotheses, so changes bring renames: hundreds to about 1,500 dated deprecations a month (K4) [O; MathlibRepo, MathlibNaming].
- **Outside identifiers.** Mathlib's list of about 1,200 famous theorems (the "1000+" list) is keyed by Wikidata identifiers, with a to-do to add a Wikidata version of its Stacks citations [O; MathlibRepo].
- **Merges and splits.** Wikidata turns a merged item into a redirect ("Never reuse merged items for other things") and bots re-point statements to it; splitting has its own procedure (Help:Split an item, not read) [O; WikidataMerge]. Mathlib's aliases map one old name to one new. No system read records a split in machine-readable form; Stacks records merges only in prose.
- **Fixed tag, changing content.** Stacks tag 005A (the definition of quasi-compactness) has three "changed the statement" events after the tag was assigned: one rewording of the definition (2021, "Formulate using subcover", from a reader's comment), one formatting edit and one unrelated commit; the history does not separate them. Its statistics list 2 direct users of the definition, while 57 of 196 statements of the topology chapter alone use the term "quasi-compact" (one agent's count of the chapter's source): the dependency graph records explicit references, not uses of a term [O; StacksTag005A, StacksTopologySource].
- **Sub-unit addresses.** Stacks gives list items (440) and equations (688) permanent tags of their own, but never a proof or a proof step. Mathlib addresses parts only in free text: 255 of its 596 Stacks citations carry a comment, most naming a part ("(1) <=> (3)", "second part"). In Mathlib's list of 100 famous theorems, 78 entries are formalised in the library or its archive, and in 18 of them one textbook theorem maps to two or more declarations [O; StacksTags, MathlibRepo].
- **Pointers to the unwritten.** Mathlib checks on every build that its outside lists name declarations that exist and are not deprecated, and prints the replacement [O; MathlibRepo]. Its list of undergraduate topics, originally gathered from a French national examination syllabus, has 130 empty entries out of 566; blueprints mark items "not ready"; π-Base requires a missing property to be "added before or alongside" [O; MathlibRepo, LeanblueprintREADME, PiBase].

**Bears on.** H4, H10, H11, H17, P5, P6, P9; Q06, Q11, Q104, Q106, Q110, Q125, Q135, Q153.

**Against.** P5 as a flat library: existing libraries give some parts of units (list items, equations) and exercises their own addresses (K14).

**Means for Archē.** Identifiers that survive are opaque and never reused, with a register of retirements whose reasons are typed (split into, merged into, wrong, duplicate of), which no library read has [I]. A permanent identifier does not freeze content: a change of meaning needs its own event type and a search for dependants by term use, not only by explicit reference. Carrying outside identifiers (Wikidata, Stacks tag, Mathlib name) on statement units might detect that two authoring runs met the same unit (Q110) [I]. Mathlib's check of outside lists shows how pointers can be kept current mechanically. None of these systems holds learner records, so how records follow a split is untested.

**Confidence.** Medium to high on the counts (machine counts reproduced by a second agent); low on transfer to a library that agents split often.

### K14. What existing libraries hold: ungrouped alternative proofs, facts about single objects, and disclosure of AI use

**Found.**

- **Several proofs.** ProofWiki keeps numbered proofs as subpages of a theorem (eight for Pythagoras, not grouped by idea). The mathlib4 repository's Archive, outside the library, holds Zagier's proof of the two-squares theorem as a separate declaration, independent of the library's proof by unique factorisation in ℤ[i]. Stacks proofs carry no tags; 10 of its 15 retired equation tags went when a proof was replaced or removed [O; ProofWikiPythagoras, MathlibRepo, StacksTags].
- **Structured facts.** π-Base holds 227 spaces, 251 properties, 948 theorems of the form "conjunction of properties implies one property", and 2,146 asserted traits out of 56,977 space–property pairs. It "does not support meta-properties"; behaviour under products is prose on property pages, and a space is related to its factors only in prose [O; no people studied; PiBase].
- **Entry gates.** π-Base accepts a new trait unless it is "already deduced by existing theorems", requires a new theorem not to be deducible, asks that a new property come with traits or theorems deciding it for several spaces (or plans to), and requires a new space to meet one of three tests: research interest, an example not yet represented, or a convenient characterisation of another space [O; PiBase].
- **Notation.** π-Base's contribution guide fixes notation and naming conventions, checked by volunteer reviewers; Mathlib has a naming guide and code linters; blueprints share a macro file. No checker of notation in prose was found among the sources read [O; PiBase, MathlibNaming, LeanblueprintREADME].
- **Provenance.** π-Base asks contributors to disclose AI tools used, closes "unedited output of an AI tool" without review, and gives the reason that "tools make different mistakes than humans, so knowing this makes it easier to spot common errors" [T; other: a curated library's written policy; PiBase].
- **Exercises as items.** Stacks gives exercises (386) and examples (449) the same permanent tags as lemmas [O; StacksTags].

**Bears on.** H4, H5, H6, H8, P5, P8; Q13, Q120, Q121, Q122, Q124, Q133, Q136.

**Against.** P5's "exercises attached to units", in part: Stacks treats exercises and examples as items of their own. P8's premise holds for the Mathlib library proper; alternatives sit in its repository's Archive.

**Means for Archē.** No library read assembles proof variants for each reader, or groups proofs by idea. A structured database of facts about products would go beyond anything found (Q133). π-Base's rule "store only what cannot be derived" doubles as a gate against duplicates. Provenance should be recorded on every unit even if it is not shown, since a curated library finds it useful to reviewers. An alternative proof could be offered to Mathlib's Archive as well as kept in Archē's own project.

**Confidence.** Medium: one page or one example in several places; the π-Base counts are machine counts.

## 3. A proposed ruling on what each content state may claim

The scouting report gave field K the ruling on what each content state may claim, taking findings from D, H and the design question on judging proofs. Those reports were not merged at revision 4195e3f, so this ruling is provisional. It rests on K1 to K8 and is this report's inference [I].

1. **A state is a claim about one stated check, not about a unit.** A unit carries one entry per claim: the claim, the check that supports it, any measured error of that check, and when it ran. What the learner sees is computed from these. The same standard applies to people and to machines.
2. **Draft** claims nothing.
3. **Machine-checked** is kept for formal checks and always names what is proved:
   - "Formal statement proved": a comparator-style pass against a reviewed statement file, with only the standard axioms and no `sorry`.
   - "Formal statement matches this sentence": earned by a person's reading against the sentence. Two independent formalisations proved equivalent by machine earn only the weaker claim "two independent formalisations agree", because both can share an error; a sampled human reading of agreeing pairs measures how often they do. Until one of these, the unit says "the match between this sentence and the formal statement has not been checked".
   - "This proof is formalised step by step": only where Archē's own Lean proof is aligned to the taught proof.
   - A repaired formal statement loses its fidelity claim until re-checked (K4).
4. **An AI reading is not "machine-checked".** If shown at all, it reads "read by a model; no error found", names the model family, and carries that check's miss rate measured on Archē's own units (by expert re-grading of a sample, or by seeded errors).
5. **Reviewed by a human** claims: one named reader, within their declared area, read the unit against its stated background and standard and found no error. It does not claim a line-by-line check. If review is sampled, the state is a claim about a batch and says so. A unit beyond any available reviewer's area stays below this state. Human reading also errs (K1, K6); whether to show it before its error is measured on Archē's units is a policy choice for the owner, not a result of the evidence.
6. **Explanations, techniques, prerequisite lists and other prose** have no machine check, and no check of any kind, with a measured catch rate. For them only "draft" and "reviewed by a human" exist today.
7. **How a learner's answer was judged** (by rule, formal check, model or person) is recorded on the evidence with its own words, kept apart from these content states (Q143).
8. **Provenance** (which agent or person wrote it, from which source) is recorded on every unit.

What this ruling leaves to the owner: whether a unit whose sentence-match is unchecked may unlock a theorem (Q42); how much review to buy; whether an AI reading, or an unmeasured human review, is shown at all.

## 4. The case study's questions

Forty-four of the case study's questions name field K. Blocking questions are in bold. "In part" means the field gives evidence that narrows the options without settling the question.

| Q | Verdict | What the field says | Where |
|---|---|---|---|
| Q06 sub-unit addresses | in part | Stacks gives list items and equations permanent tags, never proofs or steps; Mathlib addresses parts only in free text (255 of 596 citations carry a comment, most naming a part). | K13 |
| Q11 identifiers when units split | in part | Opaque, never-reused tags with retirement lines survive (403 of 403 cited tags live); names from content churn (455–1,476 deprecations a month). Merges have machine-readable precedents (Wikidata redirects, Mathlib aliases); no system read records a split; none holds learner records. | K13, K4 |
| Q13 proof variants | in part | Fixed texts numbered as subpages (ProofWiki) or separate declarations (Mathlib's Archive); none assembles step variants per reader. | K14 |
| Q24 technique context with no proof held | does not bear | — | — |
| Q25 tagging proof steps | in part | No study of agreement on technique tags. Nearest: three PhD annotators were unanimous on the first error in 48–67% of erroneous solutions; expect low agreement and measure it. | K5, K6 |
| Q42 does state gate reach | in part | Sizes the risk only: single model generations on curated hard problems failed experts 32% pooled (14–55% by model); with an AI judge's pass on top, about 1 in 6 passed proofs would still be flawed at that base rate. The ruling is the owner's. | K5, K8, 3 |
| Q66 figures and their non-visual form | in part | Formulas need MathML-level structure for assistive tools; nothing read on figures or interactive pieces. | K12 |
| Q71 trusting generated items and keys | in part | Machine hints failed 25–47%; majority voting checks the answer only; single solutions with right answers had wrong steps in 3.5–51.8%. | K7 |
| Q76 checking a typed formula | in part | CAS tests and sampling, each with documented blind spots; each item must state its sense of equality; property items may need restricted answer forms. | K10 |
| **Q93** who judges a written answer | in part | Entry: rule-checked controlled languages work for introductory proofs only. Cost: cents or less. Reliability: lenient at upper-undergraduate level, near expert agreement at competition level; harsher than teaching assistants in one small course study (o3-mini, 30 submissions). Latency: about 12 s to 6 min. What blocks is reliability, which #12 owns, and the owner's ruling on P3. | K5, K9, K11 |
| **Q95** recognising techniques in a typed proof | in part | No study measured technique recognition. Option (d) fails as stated: a formal check does not identify the technique or proof used. Option (a): AI verifiers locate errors far less well than they judge whole proofs (70.6 against 89.7 balanced accuracy), and graders at a lenient mark accepted 13 of 16 fatal-or-gap edits combined (abstract only; no split by type). A tagging call would cost cents. | K3, K5, K9 |
| Q96 how a learner writes mathematics | in part | Handwriting beat a menu editor without recognition; recognition of single expressions about 82%; controlled-language entry is checkable but hard to write; nothing on fluent typed notation by adults. | K11, K12 |
| Q98 what a passing Lean item shows | in part | Only that the statement is provable from what was available. Axioms can be restricted; named lemmas can be detected in the proof term (buildable, not built); the method cannot be certified, since lemmas can be re-proved inline (inference). | K2, K3 |
| **Q99** sentence matches formal statement | in part | Every measured check errs: back-translation passed about a third unfaithful; a two-judge criterion agreed 91.5% with humans; machine equivalence against a human-verified reference 98% precise at about 48% recall; human readers agree 70–91%; a third of a benchmark's statements built from human-written originals were wrong (authoring and porting errors not separated). A layered screen with a person adjudicating is the combination the components suggest, untested as a whole. | K1 |
| **Q100** what human review covers | in part | Tens of minutes to hours of expert time per proof; referees read for plausibility; a sampled review is a batch claim. Section 3 proposes the wording. | K6, K8, 3 |
| Q101 state per unit or per claim | in part | Per claim: the checks are of different strength; no check covers explanations or techniques with a measured rate. | K1, K2, K8, 3 |
| Q102 machine-checked for a proof by another idea | in part | Mathlib keeps one proof by intent; step alignment found once, for Euclid, with a human oracle; fill stage about $16 per proof, full cost including the oracle unknown. | K3 |
| Q103 Mathlib's definition or Archē's own | in part (inference) | A cover-only project needs import isolation or a proof-term audit; a bridge must be re-checked at each upgrade. | K3 |
| Q104 the fallback of H11 | in part | Mathlib's cut differs from textbooks (one to many) and its names churn. | K4, K13 |
| Q105 own words and licence | does not bear (licence); not covered (pipeline) | The licence half is law and out of scope. The pipeline half (what "own words" requires of authoring) was not searched; see section 5. | — |
| Q106 build order | in part | Drafted lists of unwritten targets steer real builds: Mathlib's undergraduate to-do list was gathered from a national examination syllabus; blueprints mark "not ready". Nothing on which order works better. | K13 |
| Q107 following upstream | in part | Monthly releases, aliases kept nominally six months, breaks from automation changes, bisection to the first bad commit; no hours measured. | K2, K4 |
| Q110 clusters | in part | Chapters and files are mutable groupings; identifiers outlive them. Outside identifiers might detect that two runs met the same unit (inference). | K13 |
| Q118 help without live AI | in part (cost) | A live hint turn costs about 0.1 cents (Haiku) to 13 cents (Opus); an authored ladder is paid once. Nothing on how well hints work. | K9 |
| Q120 exercises as items | in part | Stacks gives exercises permanent tags like lemmas; nothing on evidence targets. | K14 |
| Q121 what must exist before a theorem is offered | in part | π-Base's entry gates for properties and spaces are a precedent for facts; nothing for proofs or explanations. | K14 |
| Q122 admitting further proofs | in part | π-Base refuses what is derivable; no library read has a rule for further proofs of a proved theorem. | K14 |
| Q123 unsourced statements and proofs | in part | Model-written proofs failed experts at rates set by the problems chosen (32% pooled on curated hard university problems); an AI second reading misses a large share; only a formal check or a person backs them. | K5 |
| Q124 notation contract | in part | Written notation conventions exist (π-Base, Mathlib) with reviewers, code linters and shared macros; no checker of notation in prose was found among sources read. | K14 |
| Q125 completeness of must-know lists | in part | For formal proofs, dependencies can be derived from constants used; hand-written lists are unchecked; a reference graph found 2 direct users of a definition used by 57 statements of one chapter. Nothing for prose. | K3, K13 |
| Q126 recourse when a check rejects a correct answer | in part | AI judges failed 2.5–16% of expert-passed proofs (the most accurate 8.8–11%) and, in one course study, penalised unfamiliar approaches; a recourse path is needed; nothing on learners' flags. | K5 |
| Q127 does a learner write Lean | in part | Voluntary uptake low; full Lean needs dedicated hours by a teacher-developer's account; controlled language is designed to ease transfer to paper, and one self-selected study found more explicit proofs; Lean's editor panel was judged poorly accessible by one developer in 2023. | K11, K12 |
| Q131 upstream more general than taught | in part | Mathlib prefers the general form; Archē's own restatement can be proved from upstream and checked for equivalence, then re-built at upgrades. | K1, K3, K4 |
| Q133 structured facts | answers | The nearest database holds properties of single objects and implications between them; products only in prose. Option (c) exists and shows its limit. | K14 |
| Q135 what goes stale after a change | in part | A permanent tag's definition was reworded once under three "changed the statement" events that the history does not separate; reference graphs miss implicit users. | K13 |
| Q136 who writes the units | in part | Model-written proofs and keys fail at measured rates; in one agentic build, refactoring and repair agents used more tokens than provers; a curated library requires a human to vouch. | K5, K7, K9, K14 |
| Q137 what "reviewed" claims about the reviewer | in part | Referees check where they know the difficulty lies; experts graded in their own areas; supports "reviewed only within declared areas". | K6 |
| Q143 recording how an answer was judged | in part | Judges err in different directions by field and population; supports a separate recorded dimension (inference). | K5, K8, K10 |
| Q144 recording what was shown | does not bear | — | — |
| Q148 keeping a learner's writing | does not bear | — | — |
| Q153 references to the unwritten | in part | Precedents for each option: π-Base forbids dangling references; Mathlib's lists hold empty entries checked once filled; blueprints mark "not ready". | K13 |
| Q158 linear or outline display | does not bear | — | — |
| Q164 second agent standing in for review | in part | Against an unmeasured stand-in: errors correlate across models, even across providers for strong models; a grader quoted a planted flaw and passed it (compatible with its rubric). A model's issue summary for a human reviewer was found helpful by graders (time not measured). | K5, K6, K8 |
| Q165 what AI may cost | in part | Orders of magnitude per act and per unit, and a method to estimate them before use. | K9 |

## 5. What was left out, and follow-ups

**Not covered or not read.** The official CROHME 2023 report; any accuracy figure for transcribing photographed handwritten proofs; usability studies of formula editors for adults; Lurch, Naproche, Edukera and the 2025 survey of proof assistants in teaching; Nemeth against UEB braille for advanced mathematics, diagram accessibility, and LaTeX-to-MathML fidelity; the blueprints of the large Lean projects; FormalMATH, PutnamBench and miniF2F corrections; Barkallah et al. 2026 (arXiv 2605.20531), described in a search snippet as a benchmark of arXiv proofs with author-corrected errors, possibly the best next measurement on mostly-correct material; the published compute of AlphaProof, Kimina and DeepSeek-Prover; ProofBench's costs; Inglis et al. 2013 in full (closed access); LMFDB's and OEIS's identifier policies; the Stacks style guide; and the pipeline half of Q105 (what "in Archē's own words" requires of authoring: clean-room writing, paraphrase and overlap detection), which no agent searched.

**Proposed follow-ups**, each small enough for one session or one prototype:

1. *Miss-rate audit.* On 50 finished units, measure each check's catch rate (AI judge by family, a second agent, a person) both by expert re-grading of a random sample and by planted fatal, gap and harmless edits, per field and per kind of content (K5, K8).
2. *Fidelity pilot.* Formalise 20 Archē statements twice independently, prove equivalence by machine, have a person read every unresolved pair and a sample of agreeing ones, and record the shared-error rate and human minutes (K1).
3. *Judging pilot.* Run 50–200 undergraduate proofs through Haiku, Sonnet and Opus 5.5, with and without a reference proof, logging tokens, latency and agreement with two human graders (K5, K9).
4. *Step-alignment pilot.* Formalise the case study's three proofs of the product theorem step-aligned in Mathlib topology; measure effort and fragility at one upgrade (K3, K4).
5. *Accessibility check.* Convert a sample unit to MathML and test it with MathCAT and a screen reader; seek a blind mathematician's account of writing proofs (K12).
6. *Upgrade cost.* Keep a small Archē Lean project on a moving Mathlib for three months and log hours (K4).
7. *Own words.* Survey clean-room authoring and overlap detection for the pipeline half of Q105.

## 6. What the findings say about each hypothesis

Only hypotheses the findings bear on are listed.

| Hypothesis | Verdict from this field |
|---|---|
| H4 kinds of unit | Sharpened: libraries tag exercises and examples as items; formal units split one textbook statement into several (K13, K14). |
| H5 many proofs | Possible, not practised: libraries keep alternatives as separate items, ungrouped (K14). |
| H6 a proof's idea and packaging | No check identifies a proof's idea; libraries read never group proofs by idea (K3, K14). |
| H8 who produced it does not matter | Sharpened, not refuted: a curated library records provenance because it helps reviewers (testimony); evidence on judges' weakness on their own work is mixed (K5, K14). |
| H10 git, validated, checked against Lean, reviewed | Sharpened and partly against: "checked against Lean" certifies a formal statement, not the sentence (K1, K2); formulas should be stored as structure for accessibility (K12). |
| H11 source universe and fallback | Sharpened: Mathlib's statements bring its cut, generality and churn (K4, K13). Its "no drafted canon" meets a precedent: the largest formal library steers part of its build by a to-do list drawn from a national syllabus (K13). |
| H12 where Archē starts | Rule checkers of proofs work at this entry level (introduction to proof) and nowhere beyond it in what was read (K11). |
| H17 progress on connections | How learner records follow a split unit is untested anywhere read (K13). |
| H19 the interface stays out of the way | Against for rule-checked proof entry as studied, in one cohort of first-semester prospective school teachers and one optional first-year group (K11). |
| H20 the system checks a typed proof | Not supported beyond introductory proofs: no reliable judge at upper-undergraduate level (K5, K11); a formal check does not recognise which technique or proof was used (K3); cost is not the obstacle (K9). |
| H22 a faithful profile | Each way of judging carries its own bias, which the evidence record should name (K5, K10). |
| H25 AI at cost | Sized, not settled: an at-cost charge for judged proofs would be under $1 to about $234 a learner-year on Claude 5.5 models (one to three a day), up to about $700 with three-judge consensus, plus hints (K9). |
| P3 no live AI in an ordinary sitting | Cost does not require it; reliability is the real limit and latency rules out instant feedback; authoring-time references make cheap judging at use possible (K9). |
| P4 three content states | Against as three words; a ruling per claim is proposed (K8, section 3). |
| P5 one thing of one kind | Partly against a flat library: libraries give parts of units and exercises their own addresses (K13, K14). |
| P6 checkable reasons | Hand-written dependency lists go unchecked; derived ones are formal dependencies, not taught prerequisites (K3, K13). |
| P8 Archē's own Lean for alternative proofs | Supported in need (K3); its premise holds for the Mathlib library proper (K14). |
| P9 gaps set the build order | Real libraries also build from drafted to-do lists (K13); nothing on which order works better. |

## 7. Objections of the second agents, and answers

### 7.1 How the attack was run

Four agents that did not write the draft attacked it in parallel (workflow `wf_2127c351-d4e`), each given the report, the vision statement and the downloaded source texts, and told to check claims against the sources, not the report's wording. One took K1–K4; one K5–K8 and section 3; one K9–K12; one K13–K14 and the report as a whole (summary, section 4, section 6, the ticket's criteria). They raised 75 objections: none major, 37 moderate, 38 minor. Each was checked against the source text it quoted before being answered. All were accepted.

### 7.2 Objections and answers

| ID | Target | Objection (short) | Answer |
|---|---|---|---|
| formal-1 | K1, summary | The GPT-5.2 agent was not the best; other orchestrators and one-shot newest models had smaller gaps; the judge-error split rests on an LLM review | Accepted. K1 now gives all three orchestrators, the one-shot results for GPT-6 Astra and Opus 5.5, the caveats, and a lower confidence for the newest models. |
| formal-2 | K1 | "Unstable" across eight settings: the eight are a tool ablation including a no-tools baseline | Accepted; reworded as dependence on tooling. |
| formal-3 | K1, Q99 | BEq+'s 98% is against a human-verified reference; two machine formalisations can share an error; the layered screen is inference | Accepted; condition added, screen labelled [I] and untested, a sampled reading of agreeing pairs added; follow-up 2 revised. |
| formal-4 | K4, summary | The perfect-set case is an equivalent re-encoding; "quick fixes can introduce semantic drift" is an unillustrated assertion | Accepted; relabelled [T], the case described as re-encoding, "repairs can change meaning" removed from the title and summary, the precaution kept as [I]. |
| formal-5 | K3, Q102 | $15.6 covers only the fill stage; the human-preference study covered Book I only | Accepted; corrected in K3 and Q102. |
| formal-6 | K3, summary | "Done only in Euclidean geometry" is an absence claim; looser alignments exist | Accepted; now "the only step-aligned formalisation found in the sources read", with ProofFlow and MIP*=RE's gap notes; section 1.1 says absence claims are search results. |
| formal-7 | K1, summary | ProofNet errors attributed to people though authoring and porting errors are not separated; annotator did three passes | Accepted; reworded in K1, the summary and Against. |
| formal-8 | Q98, K3 | Named lemmas can be detected in a proof term; "cannot be policed" too strong | Accepted; Q98 and K3 corrected. |
| formal-9 | K4 | Removal is nominally six months, earlier with good reason; the nine-month request was made on behalf of teachers | Accepted; corrected. |
| formal-10 | K4 | Two first-breaking commits fit none of the named categories | Accepted; the seven listed by kind. |
| formal-11 | K3, section 6 | K3 bears on P4, and against H6 and H20, but section 6 omits them | Accepted; P4 added, H6 row added, H20 row cites K3. |
| formal-12 | K3 | Explicit step-aligned proofs meet more renames | Accepted; now "less exposed to automation changes, more to renames; untested". |
| formal-13 | K1 | The textbook authors also stated high confidence | Accepted; both statements given, with no measured rate. |
| checks-1 | K5, Q164, H8 | OPC measured own-model, not family; differences small and untested; QEDBench null; Kim finds cross-provider correlation | Accepted; K5 reworded, "cheapest" dropped, H8 verdict changed to "sharpened, not refuted". |
| checks-2 | K5, Q93 | OPC's best judge matched expert agreement at competition level | Accepted; a competition-level bullet added and the Against limited to upper-undergraduate level. |
| checks-3 | K5, section 3 | Seeding is not the only way to measure a miss rate | Accepted; expert re-grading of a random sample added in K5, section 3 and follow-up 1. |
| checks-4 | K5 | "About 95% correct, as Archē's library would be" is an assumption | Accepted; now an explicit assumption in the arithmetic. |
| checks-5 | K5, summary, Q164 | Seeded-error figure lost its conditions; passing at 5 after quoting a flaw fits the rubric | Accepted; conditions given (8 of 11 undisputed, hand-picked, rubric's repairable band). |
| checks-6 | Q95 | No split between fatal and gap edits, so "most announced omissions" is unsupported | Accepted; Q95 row reworded. |
| checks-7 | Q42, Q123 | Failure rates are set by problem selection, not properties of agent proofs | Accepted; K5, Q42 and Q123 reworded with the per-model range. |
| checks-8 | Q93, K5 | "Harsher on students' proofs" generalises from one small study | Accepted; Q93 and K5 now name the study and give intervals. |
| checks-9 | K6, Q164 | OPC measured no review time; graders' report is testimony | Accepted; relabelled and "measured" dropped. |
| checks-10 | Section 3 | Equivalence of two formalisations should not earn "matches this sentence" | Accepted; that route now earns only "two independent formalisations agree". |
| checks-11 | Section 3 | Asymmetric: an AI reading needs a measured miss rate, human review does not | Accepted; point 1 applies one standard to people and machines, and point 5 says showing unmeasured human review is the owner's policy choice. |
| checks-12 | Q126 | 8.8–16% matches neither the best judge nor all judges | Accepted; 2.5–16% (best 8.8–11%). |
| checks-13 | K5 | SPOT's headline covers ten sciences; on equation and proof errors o3 did better | Accepted; both figures given. |
| checks-14 | K6, Q100 | "Most graded twice" not in source; arithmetic; Hard2Verify omitted from the range | Accepted; corrected to about 45 minutes per proof and a range of tens of minutes to about 2.5 hours. |
| checks-15 | K5 | Only two judges were harsher in complex analysis; the reason is the authors' | Accepted; corrected. |
| checks-16 | K7, Q71 | ProcessBench rates are for single solutions, not majority-voted keys | Accepted; the link labelled [I]. |
| checks-17 | K5 | 60% shared wrong answers lacks the 33% chance baseline | Accepted; added. |
| checks-18 | K8 | Scouting report says the ruling bears on H8 and H20 | Accepted; added. |
| checks-19 | Section 8.3 | Sections read not given for Greiffenhagen and Beck | Accepted; added. |
| cost-1 | K9, summary | No prose cost was measured, so "checking dominates library cost" has nothing to compare | Accepted; now "unknown", with the assumed prose estimate labelled [I]; removed from the summary. |
| cost-2 | K9 | "Maintainer" agents were in-build issue fixers; half of input went to aborted agents | Accepted; reworded. |
| cost-3 | K9 title, P3 | Latency rules out instant feedback, not live AI in a sitting; figure rests on unchecked snippets; upper bound about 6 minutes | Accepted; retitled, range 12 s–6 min, snippet basis stated. |
| cost-4 | K9 | $15–$110 compares one AI judgement with double grading | Accepted; one grading about $13–$60. |
| cost-5 | K9, H25 | "Affordable" is a value judgement; consensus and Fable excluded; proofs-per-day unexplained | Accepted; H25 now "sized, not settled", consensus and Fable included, assumption explained. |
| cost-6 | Summary | "About 40 cents" only from Fable, inconsistent with the yearly range | Accepted; summary uses Claude 5.5 figures; Fable priced in K9. |
| cost-7 | K9, Q118 | Hint-turn figure has no stated assumptions; Haiku omitted | Accepted; added. |
| cost-8 | K9 | 30 billion tokens cover the whole workspace, not the 63-day proof | Accepted; corrected. |
| cost-9 | K9 | CostJudge's model-versus-humans comparison is an observation, like OPC | Accepted; relabelled O, with C kept for the effort comparison. |
| cost-10 | K9 | Bears on H10, P4, P8, Q136 | Accepted; added. |
| entry-1 | K11, H12 | Introduction-to-proof courses are Archē's entry level, not below it | Accepted; K11, H12 and H20 rows and the summary corrected. |
| entry-2 | K11 | 59% uses a different split from the other figures (73% on the authors' split); authors judge the obstacle surmountable | Accepted; corrected and added. |
| entry-3 | K11 | Exam comparison was 18 against 139, not the 7 interviewed; "research-intensive"; no exercises in week 4 | Accepted; corrected. |
| entry-4 | K11, Q127 | Transfer to paper is a design goal, not a measured effect; "five years of developing", not teaching | Accepted; corrected. |
| entry-5 | K12 | The JAWS ambiguity occurred with MathML input and is second-hand | Accepted; labelled, and "necessary but not sufficient" added. |
| entry-6 | K12, summary, Q66 | MathCAT is "used in" NVDA via an add-on and JAWS; "images carry nothing" unsourced | Accepted; wording corrected; images labelled [I] with alt text. |
| entry-7 | K12, Q127 | One developer said "tragic"; others disagreed about VS Code | Accepted; corrected. |
| entry-8 | K10 | Richardson's theorem not tied to a source | Accepted; cited as Richardson (1968), labelled not read. |
| entry-9 | K10 | Topological properties may not be decidable by a predicate | Accepted; added and labelled [I]. |
| entry-10 | Q93 | Same as checks-8 | Accepted. |
| whole-1 | Summary | Over a page; items 9–13 lack confidence; K2 has no item | Accepted; summary cut to about one page, every item carries a confidence, K2 folded into item 1. |
| whole-2 | Summary, section 5 | Absence claims stated universally; arXiv 2605.20531 described two ways | Accepted; wording now "found in the sources read"; one description in sections 5 and 8.3. |
| whole-3 | Summary, K9, Q136 | Same as cost-1 and cost-2 | Accepted. |
| whole-4 | P8, K14 | Zagier's proof sits in the Archive, outside the library; "separate lemmas" was a suggestion | Accepted; P8 verdict and K14 corrected; contributing to the Archive noted. |
| whole-5 | Summary | Same as cost-6 | Accepted. |
| whole-6 | Summary, section 3 | Same as formal-3 and checks-10 | Accepted. |
| whole-7 | H8, summary | Provenance policy is testimony; self-judging evidence is mixed | Accepted; π-Base relabelled [T]; H8 "sharpened, not refuted". |
| whole-8 | H12, K11 | Same as entry-1; Diproche cohort were prospective school teachers | Accepted; population named. |
| whole-9 | Section 6, Q106 | No rows for H6 and H17; Mathlib's to-do list came from a national syllabus, which bears on H11 and P9 | Accepted; rows added for H6, H17 and P9; H11 row and Q106 updated. |
| whole-10 | H25 | Same as cost-5 | Accepted. |
| whole-11 | Q06, K13, P5 | Stacks gives some parts formal tags, so "informal everywhere" is wrong | Accepted; corrected, and P5 marked partly against. |
| whole-12 | K13 | 255 citations carry a comment, not all name a part | Accepted; "most naming a part". |
| whole-13 | K13 | 18, not 21, entries map to two or more declarations; 22 not in Mathlib | Accepted; corrected. |
| whole-14 | Q135 | The tag was reworded once, not three times | Accepted; corrected. |
| whole-15 | K13, Q125 | 2 against 137 compares two reference counts; a term-use count is needed | Accepted; the attacker's count (57 of 196 topology statements use "quasi-compact") is used, with its source. |
| whole-16 | Q124 | Row cited K14, which said nothing on notation | Accepted; a notation bullet added to K14 and the row narrowed. |
| whole-17 | Q105 | The pipeline half of Q105 is K's, not law | Accepted; row split; section 5 lists it as not covered, follow-up 7 added. |
| whole-18 | Q158, Q25 | Table and findings disagree | Accepted; Q158 removed from K11's list; Q25 set to "in part". |
| whole-19 | Q110 | Wikidata use not in K13; detection claim is inference | Accepted; added to K13 with scope; labelled [I]. |
| whole-20 | K14 | π-Base gates softer than stated | Accepted; corrected. |
| whole-21 | K13 | Wikidata's split procedure was not read; "manual" unsupported | Accepted; corrected. |
| whole-22 | K13, K14, summary | Evidence goes partly against P5, unsaid | Accepted; Against lines added and P5 in the summary. |
| whole-23 | Sections 7, 9 | Objections unanswered and models unrecorded at the time | Accepted; sections 7 and 9 written. |

### 7.3 Check that the corrections appear

A further agent checked every answer above against the body. It found 69 of the 75 corrections fully in place and raised the points below, all accepted and now corrected.

- The summary still said deprecations are "removed after about six months" (formal-9): now "nominally after six months, earlier with good reason".
- K1's Against and the Q99 row lacked formal-7's hedge on authoring against porting errors: added.
- K5's sentence on own-model judging (checks-1) said "scored ... lowest, 1 to 4 points"; the source table measures judging accuracy, with judges as columns, and the gaps are 1.2, 1.8 and 7.9 points: now "least accurate ... about 1 to 8 points".
- The H19 row did not name the populations (whole-8): added.
- K9 cited "20–25 minutes per grading act" from K6 after K6's correction had dropped it (cost-4 against checks-14): restored in K6 as inference.
- K9 said prose at $3–$50 a unit "overlaps" $300 a target (cost-1): now "below", with the caveats.
- Section 7.1 miscounted the severities: now 37 moderate and 38 minor.
- The H25 row's lower bound did not match K9's Haiku figure: now "under $1".
- The P6 row and Q125 said hand-written dependency lists go unchecked without a finding saying so: K3 now says it of blueprint `\uses` lists, and lists P6.
- K13's "all 403 tags live" now notes two placeholder tags in a test file outside the count.

The summary was then cut further on an adviser's review.

### 7.4 What the second agents tried and could not break

They reproduced the Lean documentation quotes; ProofNet's 118 of 371, BEq+'s 98.0 and 48.3, Herald's 101 of 151 and Wu's 38 of 150; the audit's 10,318, 4,833 and 398; the deprecation counts within 5% by a different pattern; the pinned Mathlib file and its `assert_not_exists Ultrafilter`; QEDBench's leniency and harshness figures and the base-rate arithmetic (about 2% and 1 in 6); Weber's 2–5–1 split and Greiffenhagen's counts; ProcessBench's and Pardos's figures; every cost figure in K9 from the stated assumptions and prices, and the prices against the provider's table; CostJudge's figures; the STACK and WeBWorK mechanisms and the Cardano identity (with x the left-hand side, x³ + 6x − 20 = 0, whose only real root is 2); the Stacks, π-Base and Mathlib list counts; that all 44 field-K questions have a row; and that the report contains no personal detail of the owner.

## 8. Sources and how they were read

Each source is labelled by the best reading made in this session. "Flag" marks a source that matters and was not read in full or in part; the owner may wish to fetch it.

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
| Richardson1968 | Richardson (1968). Some undecidable problems involving elementary functions of a real variable. Journal of Symbolic Logic 33(4). | not read; stated from memory | |
| Carl2022 | Carl, Lorenzen, Schmitz (2022). Natural language proof checking in introduction to proof classes: first experiences with Diproche. EPTCS 354. arXiv:2202.08131. | read in part (system, course, submissions, questionnaire, conclusion) | |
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
| BeyondComp2026 | Zhang et al. (2026). Beyond compilation: evaluating faithful natural-language-to-Lean statement formalization. arXiv:2606.31002v4. | read in part (sections 2–5, tables, appendix J.5) | |
| Poiroux2025 | Poiroux, Weiss, Kuncak, Bosselut (2025). Reliable evaluation and benchmarks for statement autoformalization. EMNLP 2025, arXiv:2406.07222. | read in part (section 3, 4.2, appendix A.2) | |
| Herald2025 | Gao et al. (2025). Herald: a natural language annotated Lean 4 dataset. ICLR 2025, arXiv:2410.10878. | read in part (pipeline, appendix D) | |
| Pistis2026 | Mao et al. (2026). Does the proof prove it that way? Faithful formalization of Elements proofs. arXiv:2608.15432. | read in part (evaluation, Table 2, related work, limitations, appendix A.3) | |
| Fonseca2017 | Fonseca, Zhang, Wang, Krishnamurthy (2017). An empirical study on the correctness of formally verified distributed systems. EuroSys 2017. | read in part (abstract, section 1, Figure 3) | |
| GrowingMathlib2025 | Baanen et al. (2025). Growing Mathlib: maintenance of a large scale mathematical library. CICM 2025, arXiv:2508.21593. | read in part (sections 1, 3, 5, 6, 8) | |
| DownstreamDashboard | Mathlib downstream report, snapshot of 30 November 2026. <https://leanprover-community.github.io/downstream-reports/> | read in full (one snapshot) | |
| ZulipDifferentProofs | Lean Zulip, "Different proofs for the same theorem", August 2025. | read in full | |
| LeanblueprintREADME | Massot. leanblueprint README. <https://github.com/PatrickMassot/leanblueprint> | read in part (commands, macros) | |
| MathlibPinnedSource | Mathlib/Topology/Defs/Filter.lean at the commit pinned in `lean/lakefile.toml`. | read in part (imports, assertion, definition) | |
| ArcheCI | This repository's CI run of 22 November 2026 (job timings via the GitHub API). | read in full | |
| MIPstarRE2026 | Lu, Deng, Zhu, Ji (2026). Long-horizon autoformalization of a core theorem underlying MIP*=RE. arXiv:2609.19814. | read in part (abstract, 2.1–2.2, appendix E.10, gap-note passages) | |
| ProofFlow | Cabral et al. (2025). ProofFlow. | known only from Pistis2026's account | |
| LeanArchitect2026 | Zhu et al. (2026). LeanArchitect: automating blueprint generation. arXiv:2601.22554. | search snippet only | flag |
| OssSecurity2026 | oss-security post on a Lean kernel soundness issue, 2 August 2026. | search snippet only | flag |
| AssertExistsDocs | Mathlib documentation, `assert_not_exists`. | search snippet only (its use seen directly in MathlibPinnedSource) | |

### 8.3 What AI checks and human review catch

| Key | Source | How read | Flag |
|---|---|---|---|
| QEDBench2026 | Gonzalez et al. (2026). QEDBench: quantifying the alignment gap in automated evaluation of university-level mathematical proofs. ICML 2026, arXiv:2602.20629v3. | read in part (sections 1–4.2; appendices F, J, O; the 124-page appendix otherwise searched) | |
| OPC2026 | Dekoninck et al. (2026). The Open Proof Corpus. ICLR 2026, arXiv:2506.21621. | read in part (sections 3–5.2, Tables 2, 3, 6, 7, 8) | |
| ProcessBench2024 | Zheng et al. ProcessBench: identifying process errors in mathematical reasoning. arXiv:2412.06559. | read in part (3.2, Table 2, section 4) | |
| Hard2Verify2025 | Pandit et al. (2025). Hard2Verify: a step-level verification benchmark for open-ended frontier math. arXiv:2510.13744. | read in part (sections 1, 3, 5, Table 2) | |
| SPOT2025 | Son et al. (2025). When AI co-scientists fail: SPOT. arXiv:2505.11855. | read in part (abstract, sections 1–3, Tables 1–2) | |
| VerifGap2026 | Cheng (2026). The verification gap: auditing proof progress and repair on IMO 2026. MATH-AI workshop poster, NeurIPS 2026. <https://neurips.cc/virtual/2026/168514> | abstract only (full paper blocked) | flag |
| Kim2025 | Kim, Garg, Peng, Garg (2025). Correlated errors in large language models. ICML 2025, arXiv:2506.07962. | read in part (abstract, sections 1, 3, 4) | |
| Mahinpei2026 | Mahinpei, Druchyna, Horta Ribeiro (2026). When LLMs help and hurt teaching assistants in proof-based courses. arXiv:2602.23635. | read in part (sections 3–4.1, Table 1) | |
| Pardos2024 | Pardos, Bhandari (2024). ChatGPT-generated help produces learning gains equivalent to human tutor-authored help. PLOS ONE 19(5). | read in part (methods, RQ1) | |
| Greiffenhagen2024 | Greiffenhagen (2024). Checking correctness in mathematical peer review. Social Studies of Science 54(2). | read in part (introduction, methods counts, "Responsibility for correctness", "Checking correctness in practice", opening of "Mistakes and gaps") | |
| Weber2008 | Weber (2008). How mathematicians determine if an argument is a valid proof. JRME 39(4). | read in part (author's manuscript: 4.1, 5.1, Table 1) | |
| Inglis2013 | Inglis, Mejia-Ramos, Weber, Alcock (2013). On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2). | search snippet only in this session; read in part by the field B report (`proof-learning.md`, finding B8), which the owner can consult | |
| Beck2025 | Beck, Eckman, Kern, Kreuter (2025). Bias in the loop: how humans evaluate AI-generated suggestions. arXiv:2509.08514. | read in part (abstract, section 4 design, 5.1 results, limitations) | |
| Berzak2016 | Berzak et al. (2016). Anchoring and agreement in syntactic annotations. EMNLP 2016. | abstract only | |
| Koyama2020 | Koyama et al. (2020). Effectiveness of double checking to reduce medication administration errors. BMJ Quality & Safety 29(7). | abstract only | |
| Barkallah2026 | Barkallah, Bailey, Wen, Abouzaid, Ma (2026). Pseudo-formalization for automatic proof verification. arXiv:2605.20531. Described in a snippet as including a benchmark of arXiv proofs with author-corrected errors. | search snippet only; not used for any claim | flag |

### 8.4 Cost

| Key | Source | How read | Flag |
|---|---|---|---|
| AnthropicPrices | Anthropic first-party API prices, as cached on 3 November 2026 in the provider's own reference bundled with this session's tools. | read in part (price table and notes) | |
| CostJudge2026 | Grayzel (2026). Cost-effective automated judging of natural-language mathematical proofs. arXiv:2608.00004v2. | read in part (sections 1–6, appendices A–F) | |
| MathArena2025 | Balunović et al. MathArena. arXiv:2505.23281. | read in part (4.3, Tables 5, 13); not used for a claim in the final text | |
| Goedel2 | Lin et al. Goedel-Prover-V2. arXiv:2508.03613. | read in part (3.2, Table 3); not used for a claim in the final text | |
| Veritas2026 | VERITAS: verifier-guided proof search for zero-shot formal theorem proving. arXiv:2606.19399. | read in part (second reader: abstract, 1, 3.3, limitations) | |
| TextbookFormal2026 | Gloeckle et al. (2026). Automatic textbook formalization. arXiv:2604.03071. | read in part (sections 1, 3, Tables 2–3, appendix A) | |
| StrongPNT | Math Inc. Strong PNT project page. <https://math-inc.github.io/strongpnt> | read in full; not used for a claim in the final text | |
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
| StacksTopologySource | The Stacks project source, topology chapter (master), counted by an attacking agent for uses of "quasi-compact". | read in part (statements machine-counted) | |
| MathlibRepo | leanprover-community/mathlib4 at commit 84a7b3cf (30 November 2026): docs/*.yaml, scripts/yaml_check.py, scripts/check-yaml.lean, CI workflow, Archive headers, attributes machine-counted. | read in part | |
| MathlibNaming | Mathlib naming conventions. <https://mathlib.org/contribute/naming.html> | read in part | |
| ZulipDeprecation | Lean Zulip, "Deprecation policy" thread. | read in part (one of three cited threads) | |
| WikidataMerge | Wikidata, Help:Merge. | read in part | |
| KerodonTags | Kerodon, tags page. <https://kerodon.net/tags> | read in full | |
| Freek100 | Wiedijk, Formalizing 100 theorems (2026-11-01). <https://www.cs.ru.nl/~freek/100/> | read in part; not used for a claim in the final text | |
| PiBase | pi-base/data repository (CONTRIBUTING.md, spaces, properties, theorems), commit 3e5220e. | read in part (contribution rules read; files machine-counted) | |
| ProofWikiPythagoras | ProofWiki, Pythagoras's Theorem. | read in part | |
| LMFDBLabels, DART, StacksStyle | LMFDB label pages; Database of Ring Theory; Stacks style guide. | search snippet only or not read | flag |

## 9. How this report was made

**Phases and agents.**

| Phase | What it did | Agents | Subagent tokens | Running time |
|---|---|---|---|---|
| Plan | Main session read the brief, the vision statement, the index, the case study's 44 field-K questions and the scouting report's sections 3.1.12 and 3.1.22, and split the field into five streams. | 0 | — | — |
| Sweep and re-read (`wf_f59def71-2f2`) | Five sweep agents, at most three at once, each followed by a second agent who re-downloaded the key sources and checked every claim. 87 claims: 20 confirmed, 61 corrected, 5 overstated, 1 not checked. | 10 | about 1.88 million | about 47 minutes |
| Draft | Main session wrote the draft from the merged notes. | 0 | — | — |
| Attack (`wf_2127c351-d4e`) | Four attackers in parallel, given the report and source texts; 75 objections. | 4 | about 0.89 million | about 21 minutes |
| Corrections | Main session checked each objection against its quoted source and corrected the body. | 0 | — | — |
| Correction check | One agent checked that every correction marked in section 7 appears in the body; ten further fixes followed (7.3). | 1 | about 0.17 million | about 4 minutes |

**Cost record.** 15 agent runs in all, at most 4 at once (the attack; the sweep ran at most 3 search-heavy agents at once). About 2.9 million subagent tokens. About 1.6 hours elapsed from the start of the session (21:21 UTC) to the final commit, with no stalls.

**Models.** The main session ran on claude-opus-5-5, the configured model, which the session's record shows serving its turns. Workflow agents and the checking subagent inherited the session model; this was not verified per agent. An adviser model (claude-fable-5-2, as set in the branch's settings) was consulted twice: the first call was rate-limited, the second reviewed the corrected report and led to the final fixes (Q95's verdict, a cross-check of section 4 against the findings, labels, the summary's length, accessibility wording). No fallback was recorded.

**Refused or failed.** No web search was refused. Downloads failed for the WeBWorK documentation (connection reset; the source code was read instead), the Southampton eprint (an HTML page was returned), the Mathlib source archive (refused for this session; a git clone worked), and the full Verification Gap paper (a browser challenge). No agent failed. The Workflow tool worked for both runs.

**Limits.** Everything rests on documents, systems and benchmarks; no learner, mathematician or reviewer was consulted, and no Lean was compiled. Model-dependent rates will drift. The reports of fields D and H and of design question #12 were not merged at revision 4195e3f.
