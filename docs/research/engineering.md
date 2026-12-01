# Field K report

*Engineering that constrains the approach: how a learner writes mathematics on a screen, pipelines for AI-written and machine-checked content at scale, and what AI costs at authoring and at use.*

## Summary for the owner

*Revised in round two.*

**What was done.** Round two: five agents re-read fields D, H, E, M and #12 and their sources and searched AI policies; three attacked. No learner took part.

**Findings, what each means, and confidence.**

1. *Lean proves a formal statement, not that it says what the prose says* (K1, K2; H10, P4). "Proved" and "matches this sentence" are separate claims, and every check of the second errs, people included. *High.*
2. *A check does not say which proof was given* (K3; H5, H6, H20, P8). A taught proof is checked only if Archē formalises that proof. *High on the limit; low on the cost.*
3. *Mathlib moves monthly* (K4; H10, H11). Pointers into it need scheduled migration, and a repaired formal statement loses its fidelity claim. *Medium.*
4. *AI judges pass many flawed proofs at university level* (K5; H8, H20, P3, P4). The authors' primary judge passed 34–38% of the proofs experts failed. An AI reading is a screen. *Medium; rates drift.*
5. *Human review ranges from line-by-line reading to a plausibility check* (K6, K15; H10, P4). No error rate for it was found. "Reviewed" names its reader, area, written standard and coverage, and says its error is unmeasured. *High that review varies; medium on the standard.*
6. *Machine-written keys fail at measurable rates* (K7; H8). A majority vote checks only the answer, so worked keys need a check of each step. *Medium.*
7. *Each claim carries its own state* (K8, K15–K17; P4, H10). A state names its check, standard, error (or "unmeasured") and what it did not check. "Machine-checked" splits by strength; "matches this sentence" is separate (R2.4). In one study of lay adults, a sentence on what was not done moved credibility as much as a full explanation. *Medium; untested with learners.*
8. *Order* (K18). Hard certificates run first; the person judges before seeing any machine verdict, flag or issue list, since machine output shown first anchored reviewers elsewhere. *Low.*
9. *Provenance* (K19; H8). Six of twelve written policies treat machine-written work differently, never more leniently; arXiv and four publishers keep one standard with disclosure. K proposes one admitting check for every author, with provenance recorded. *Medium on the policies; low on the clause.*
10. *Cost does not force P3; reliability does* (K9; H25, P3). A judged proof costs from under a cent to about 20 cents, and an expert's grading $13–$60. *Medium.*
11. *Typed formulas can be checked by rule* (K10; H22). Each item states its sense of "equal". *High.*
12. *Rule-checked proof entry works for introductory proofs* (K11; H12, H19, H20). It suits P3, but it is a second skill to learn. *Medium there; low beyond.*
13. *Accessibility constrains storage* (K12; H10, H19, H20). Store formulas as structure that converts to MathML. *Low.*
14. *Lasting identifiers are opaque and never reused* (K13; H10, P5, P6). Archē's should be too, with typed retirements. *Medium to high.*
15. *Libraries keep alternative proofs ungrouped and ask for AI use to be disclosed* (K14; H5, H8, P5). Store only what cannot be derived, and record provenance. *Medium.*

**Against a hypothesis.**
- H10 read as a guarantee (K1).
- H6 and H20 where they rest on a formal check (K3).
- H19 for rule-checked entry (K11).
- H20 beyond introductory proofs (K5, K11).
- P4 as written (K8).
- P5 as a flat library (K13, K14).
- H8 as a description of Mathlib's, OEIS's and Wikipedia's practice (K19). It can still stand as Archē's policy.

**What stays unknown.** Any check's error on Archē's units, human review included; how learners read state marks; how fluent adults and blind learners enter proofs.

**For the owner to rule.** The provenance clause; which checks admit a sentence-match; whether an unchecked one may unlock a theorem (Q42); whether to show states with unmeasured error; the house standard; the review budget, against R2.5's checks (Q100).

**Ideas not considered before.** Judge blind first, then log how often the machine's issues change the verdict.

## Contents

1. What this report is, and how to read it
2. Findings K1 to K14
3. A proposed ruling on what each content state may claim
4. The case study's questions
5. What was left out, and follow-ups
6. What the findings say about each hypothesis
- Follow-up (round two): what each content state may claim (findings K15 to K19, the revised ruling, the checks each state requires)
7. Objections of the second agents, and answers
8. Sources and how they were read
9. How this report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field K is "engineering that constrains the approach". This report keeps only engineering facts that could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted (the inclusion test). The application stack, sync into a database, an MCP server and a cross-platform standard are out of scope, and so is licensing, which is law.

Three neighbouring reports overlap. The design question on judging written proofs (#12) owns how reliably a learner's proof can be judged; field H owns what AI does to learning and how learners read labels; field E owns formal libraries as structures of knowledge. This report takes the engineering side of each: what a check certifies, what entry formats allow, what things cost, and, as the scouting report assigned, the ruling on what each content state may claim (section 3 in round one; R2.4 in round two, revised in round two).

Claims that something does not exist ("no study was found", "no library read") are results of the searches in this session, not of a systematic review.

### 1.2 Labels

- **H1–H27** are the vision statement's hypotheses. **P1–P9** are its nine unruled proposals in the order listed, numbered as in the first case study: P1 no points or streaks; P2 the profile drawn from ordinary work; P3 AI spent when a unit is made, not when a learner acts; P4 three visible content states (draft, machine-checked, reviewed by a human); P5 a unit is one thing of one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 alternative formalised proofs in Archē's own Lean project; P9 gaps on learners' routes set the build order.
- **Q06, Q11, …** are the first case study's questions (its section 5).
- **K1–K14** are this report's round-one findings; **K15–K19** were added in round two (revised in round two).

### 1.3 How evidence is graded

Each claim ends with a label in square brackets: kind of evidence, who was studied, and sources.

- Kind: `C` controlled study (a variable was manipulated); `O` observation; `T` expert testimony; `I` this report's own inference, including arithmetic on reported figures.
- Who was studied: school pupils, undergraduates, mathematicians, or another population named exactly. Much of this field studies no people: it observes documents, software or models. Those labels read "no people studied" or name the system, for example "other: LLM judges on competition proofs". No source read studied the fixed audience, adults who study proof-based mathematics for years for its own sake.

**Technical terms.** *Lean* is a proof assistant: a program that checks proofs written in its formal language. *Mathlib* is Lean's main library of formalised mathematics; the repository pins one version of it. The *kernel* is the small part of Lean that finally checks a proof. *Formalisation* (or *autoformalisation*, when a model does it) is writing a statement or proof in Lean; *informalisation* is the reverse. A *statement fidelity* check asks whether a formal statement says what the prose says. An *LLM judge* is a language model asked to grade a proof. *Leniency* is the share of proofs that experts failed and a judge passed; *harshness* the share experts passed and a judge failed. *Tokens* are the units in which models read and write text and are priced. For one provider's English encodings a word is about 1.33 tokens (OpenAITokens); no tokens-per-word figure is published for Claude, whose provider says its current tokenizer uses up to 1.35 times the tokens of earlier ones (AnthropicRefTokenizer), so this report assumes 1.3 to 1.5, possibly low for formula-heavy text [I] (revised in round two).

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
- **Two LLM judges from different families both scoring 9/10 or more**: agreed with a three-reviewer human majority on 54 of 59 outputs (91.5%); humans confirmed about 96% of its acceptances by majority (70–74% if every reviewer must agree; K16) but only 77–81% of its rejections. The two judges were highly correlated [O; BeyondComp2026] (revised in round two).
- **LLM auditors of existing formal statements**, on a 92-problem set enriched with known errors: recall 0.80–0.91, precision 0.20–0.30; they found missing content better than wrong encodings (F1 0.36–0.51 against 0.10–0.18). The authors recommend them as a high-recall screen, with "human review ... the gold standard for final adjudication" [O; other: LLM auditors on Lean benchmark statements; Faults2026].
- **A machine check that a candidate is equivalent to a human-verified reference** (BEq+, a heuristic derivability check, not a full proof of equivalence; revised in round two): precision 98.0%, recall 48.3% on 3,752 human-labelled pairs [O; Poiroux2025]. In the 2026 study a variant certified 67 of 137 differently encoded pairs (48.9%) against expert-confirmed anchors and left the rest unresolved, not refuted [O; BeyondComp2026]. No study measured two *independent machine* formalisations proved equivalent; errors of different models are correlated, as the 2026 authors note, so such a pair can share an error.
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

**Means for Archē.** Pointers into Mathlib (anchors, learner targets, formal statements) will meet renames within months and can be migrated mechanically from the aliases; Mathlib checks its own outside lists this way on every build (K13). As a precaution, a formal statement repaired after an upgrade should lose its fidelity claim until re-checked [I; no instance of a repair changing meaning was found]. Mathlib's downstream service builds its registered projects against the newest Mathlib twice a day, bisects a failure to the first bad commit with the hopscotch tool, and offers actions that move a project's pin on a schedule [O; no people studied; DownstreamDashboard, DownstreamREADME]; how widely projects outside it work this way was not measured (revised in round two). No source measured the hours an upgrade costs.

**Confidence.** Medium. The deprecation counts are pattern counts on one commit; the dashboard is one day.

### K5. AI judges pass many flawed proofs at university level

**Found.**

- **University level.** QEDBench graded more than 1,300 machine-written proofs of 272 upper-undergraduate and early-graduate problems with PhD experts (two per problem where possible, a third to adjudicate). Experts passed 67.7%. On the expert rubric, the share of expert-failed proofs that a judge passed was 38.0% for the authors' primary judge (GPT-5.2 Pro, the lowest of seven), 39.6% for DeepSeek-V3 and 74.8% for Llama 4 Maverick; with a course-specific rubric the primary judge's fell to 34.4%. It failed 8.8% of expert-passed proofs (11.0% on the course rubric); across the seven judges this harshness ran from 2.5% to 12.3% (3.4% to 16.1% on the course rubric). By overall agreement the most accurate judge was Gemini 3 Pro (82.7%; leniency 43.0%, harshness 5.2%) (revised in round two: round one called GPT-5.2 Pro the best judge). Judges inflated scores in combinatorics (up to +0.36); in complex analysis two judges (DeepSeek-V3, Grok 4) were harsher than the experts (−0.14, −0.15; the range across judges was −0.15 to +0.03), which the authors attribute to penalising steps experts accept. The authors report that judges' written critiques "frequently identify substantial mathematical flaws while still assigning a passing or overly generous score" [O; other: LLM judges against PhD graders on LLM-written proofs; QEDBench2026].
- **Competition level.** In the Open Proof Corpus (competition proofs, 43% correct, graded pass or fail), the best judge (GPT-5) agreed with the expert label 89.3% of the time, close to the 90.4% agreement between two expert graders [O; other: LLM judges and former olympiad participants; OPC2026].
- **Seeded errors.** The only seeded-error study found (abstract only): 24 single edits made by agents to 8 hand-picked olympiad proofs that model graders had accepted, none checked by an expert. Requiring two frontier graders both to pass at a mark of 5 of 7 accepted 13 of the 16 fatal or gap edits (8 of 11 on undisputed labels; the other labels unconfirmed), "though a grader quoted the edited passage in each". The rubric scores "a small error that is straightforwardly repairable" at 5–6 of 7, so passing at 5 after quoting a flaw is compatible with the rubric. At a mark of 7, read after the fact, every fatal edit was rejected, and most harmless ones too. No split between fatal and gap edits is given [O; other: two LLM graders on edited olympiad proofs; VerifGap2026].
- **Finding and locating.** On 200 olympiad-level responses annotated step by step by PhD experts (more than 500 hours), the best verifier reached 89.7 balanced accuracy on whole responses but 70.6 at locating the first error; weaker verifiers call nearly every step correct [O; other: LLM verifiers; Hard2Verify2025]. On 83 research papers in ten sciences with 91 known errors, the best model in 2025 found 21.1% of them with 6.1% precision; on the 37 equation or proof errors its rate over four attempts was 62.6%, against 37.8% over all errors [O; other: LLMs on published papers; SPOT2025].
- **Shared blind spots.** Across 71 models on 14,042 multiple-choice questions, when two models were both wrong they chose the same wrong answer about 60% of the time, against 33% by chance; errors were more correlated within a provider, and larger, more accurate models had highly correlated errors even across providers [O; other: LLMs on multiple-choice benchmarks; Kim2025]. In the Open Proof Corpus, three of four judges were least accurate when judging their own model's proofs, about 1 to 8 points below their next-lowest cell, with overlapping intervals and no test reported; QEDBench's regression found same-family self-preference negligible [O; OPC2026, QEDBench2026].
- **On learners' proofs, one study found the error running the other way.** On 30 student submissions to one proof question in a computer-science course, an o3-mini grading pipeline agreed with teaching assistants on solution quality in 63–67% of subproblem gradings (pooled; 95% intervals about 42–83%), against 87% between the assistants. It found real mistakes but graded them harshly, demanded steps the course lets students skip, and marked down approaches different from the instructor's [O; undergraduates' submissions, graded by teaching assistants and a model; Mahinpei2026].

No study was found that measures any check's miss rate on material that is mostly correct, as a reviewed library would hope to be. QEDBench's material was two-thirds correct; the seeded-error study had 16 fatal or gap texts. The failure rates of model-written proofs in these benchmarks are set by the problems chosen: in QEDBench single generations by five 2025 models on curated hard problems failed 32% pooled (14% to 55% by model); the Open Proof Corpus chose competitions aiming at about 50% model accuracy [O; QEDBench2026, OPC2026].

**Arithmetic** [I]. Suppose QEDBench's primary judge's rates held and 5% of a library's proofs were flawed (an assumption, not a measurement): about 2% of the proofs the judge passed would still be flawed, and about 9% of valid proofs would be held back. At QEDBench's own base rate (a third flawed), about 1 in 6 passed proofs is flawed. The rates come from another level and other models, and QEDBench shows they differ by field.

**Bears on.** H8, H10, H20, H22, P3, P4; Q25, Q42, Q93, Q95, Q123, Q126, Q136, Q143, Q164.

**Against.** H20 as a system that checks a typed proof unaided at university level: on this evidence an AI judge cannot carry that alone. At competition level the best judges match expert agreement, so the limit is one of level and field, not of AI judging as such.

**Means for Archē.** An AI reading is a screen, not a certificate. A second reader from a different model family reduces shared blind spots without removing them. A judge should be calibrated per field and logged by what it flags, not only by its score. Its miss rate on Archē's own material can be estimated by expert re-grading of a random sample, or more cheaply by seeding errors, whose transfer to natural errors is untested [I]. How a learner's answer was judged (rule, formal check, model, person) is a different guarantee each time and belongs on the evidence record (Q143) [I].

**Confidence.** Medium that AI judges are unreliable alone at upper-undergraduate level today. The rates are 2025–2026 model versions and will drift; the direction of error depends on field and rubric.

### K6. Human review is one person's reading against an assumed background, from line by line to plausibility (revised in round two)

**Found.**

- **Agreement.** In the Open Proof Corpus (more than 5,000 machine-written competition proofs), about 10% were graded twice by former olympiad participants, who agreed on correctness 90.4% of the time. The authors' estimate of about 5% individual error assumes independent, symmetric errors and cannot see errors both missed. After several hundred proofs, graders also saw a model's summary of possible issues, with no verdict; they reported that it improved their efficiency and accuracy (time was not measured), and agreement between that model and the humans did not change significantly, a check that no bias was introduced [T and O; other: former olympiad participants grading LLM proofs; OPC2026]. On school and competition solutions, three PhD-level annotators agreed unanimously at the first round on where the first error lay for 47.8–66.7% of erroneous solutions, and about 30% of solutions were dropped for lack of consensus [O; other: PhD-level annotators; ProcessBench2024].
- **What referees do.** In 95 interviews (87 with journal editors, 8 with publishers' staff), editors and referees said they do not read line by line; they look for the "turning points", skip what seems plausible, and place responsibility for correctness on the author ("I open to page 37, because I know that this is where the action has to be") [T, interviewees' accounts; mathematicians (editors) and publishers' staff; Greiffenhagen2024]. The more than 100 referee reports it also studied range from "I can certify" to "I did not check everything in detail" [O; Greiffenhagen2024] (revised in round two).
- **Standards differ.** Eight mathematicians broadly agreed on most of eight number-theory arguments but split 2 valid, 5 invalid, 1 other on a five-line student proof that skipped a step, because they did not know what a transition-to-proof course lets students assume [O; mathematicians, n = 8, think-aloud; Weber2008]. In a judgement task, 109 research-active mathematicians (56 of them doctoral students), told the proof was of a kind a recreational journal might publish, split 29 valid to 80 invalid on one contested calculus proof; applied mathematicians accepted it more often (p = .002) [O; mathematicians including doctoral students; Inglis2013, read in full in round two; see K15] (revised in round two: round one called it a survey and had read a snippet).
- **Time.** QEDBench reports at least 1,000 hours of PhD grading for about 1,360 proofs, double-graded where possible: on the order of 45 minutes of expert time per proof, including written justifications and marked-up solutions, or roughly 20–25 minutes per grading act if every proof was graded twice [I, from O; QEDBench2026]. Hard2Verify's step-level annotation took more than 500 hours for 200 olympiad responses, about 2.5 hours each [O; Hard2Verify2025]. Checking one machine-written algebra hint took 37.6 seconds [O; Pardos2024].
- **Solving first or verifying.** No study in mathematics was found that compares a reviewer who works the problem before seeing a draft with one who checks it. Outside mathematics the evidence is thin and leans towards an independent first reading (revised in round two; round one called it mixed): 2,784 online adults reviewing simulated AI pre-annotations caught 31% of errors that needed understanding of the rules against 82% of spelling errors, with no arm working from scratch [C; other: adult crowd workers; Beck2025]; reviewing a parser's output anchored annotators towards its errors, against reviewing a human's annotation, though not where two parsers agreed [C; other: five trained student annotators; Berzak2016, read in part in round two]; a review of hospital double-checking found insufficient evidence that double checking lowers error, few studies separated independent from primed checks, and in one simulation independent checks found errors more often [O; other: systematic review of hospital medication studies; Koyama2020, read in part in round two] (revised in round two; K18 adds the controlled studies on what a reviewer sees first).

**Bears on.** H8, H10, P4; Q25, Q100, Q137, Q164.

**Against.** P4's "reviewed by a human" read as "checked line by line" or as one fixed standard. Read as "never line by line" it overstates too: interviews describe selective reading, but referees' self-reports are split on skipping lines, and one survey highly endorses step-by-step checking (K15, revised in round two).

**Means for Archē.** "Reviewed by a human" can honestly claim: one named reader, within their area, read it against a stated background and found no error. A unit must state what it assumes known, or two careful readers will disagree on whether a step is a gap [I]. With one reviewer and tens of minutes to hours per proof, reviewing every proof is not possible beyond a small library; a sampled review is a claim about a batch, and must say so (Q100). A model's issue summary given to the human reviewer, without a verdict, is a precedent graders found helpful; whether it saves time is unmeasured. Round two places it after the reviewer's own verdict (K18, R2.4 G6; revised in round two).

**Confidence.** Medium. Agreement figures are competition-level; the referee evidence is testimony; the solving-first question is open.

### K7. Machine-written keys and hints fail at measurable rates, and checking the final answer misses wrong steps

**Found.** ChatGPT-3.5 hints for about 75 college-textbook algebra and statistics problems failed a quality check in about 32% of cases (25–47% by subject), rated by six undergraduates (Fleiss' kappa 0.86–0.93); every failed hint had a wrong answer and wrong work. Taking the most common final answer of 10 generations cut wrong final answers to 0–13% by subject [O; other: model-written hints rated by undergraduates; Pardos2024]. A correct final answer can hide a wrong step: among single model solutions whose final answer was correct, PhD-level annotators found an erroneous step in 3.5% (grade-school), 18.8% (MATH), 32.2% (OlympiadBench) and 51.8% (Omni-MATH), counted on the solutions the annotators agreed on [O; other: PhD-level annotators on LLM solutions; ProcessBench2024]. Majority voting checks only the answer, so a similar gap behind majority-voted keys is likely [I].

**Bears on.** H8, P3, P4; Q71, Q136.

**Means for Archē.** A key checked by majority of answers is a check of the answer, not of the worked solution. Worked keys need a check of each step: a formal proof, a template family resting on one proved lemma, or a person. No university-level study of machine-written exercises was found.

**Confidence.** Medium; the model in Pardos is old and the material below Archē's level.

### K8. The three content states cannot stand as three bare words

**Found** [I, from K1–K7]. "Machine-checked" in P4 covers at least four claims of very different strength: a formal statement is proved (near-certain, K2); it says what the sentence says (uncertain, K1); the formal proof follows the taught proof (rarely checkable, K3); a model read the text and found no error (a screen with a large miss rate at university level, K5). One word on a unit would claim the strongest while delivering the weakest. No check of any kind, human or machine, has a measured catch rate for explanations, techniques or prerequisite lists. "Reviewed by a human" ranges from line-by-line reading to a plausibility check, against an assumed background (K6, K15; revised in round two).

**Bears on.** P4, H8, H10, H20, H22; Q42, Q100, Q101, Q143, Q164.

**Against.** P4 as written.

**Means for Archē.** R2.4 gives the revised ruling; section 3 keeps round one's (revised in round two).

**Confidence.** Medium. The round-one ruling was provisional until D, H and #12 reported; round two reconciled it with them and with E and M, and the ruling now stands in the round-two section (R2.4), still untested with learners (revised in round two).

### K9. Cost does not force P3; reliability does, and latency rules out instant feedback

**Found.**

- **Judging a proof.** On 200 olympiad proofs with a reference solution supplied, judging cost $0.16 per proof with Claude Opus 4.7, $0.035–$0.14 with Gemini 3.1 Pro and $0.0016 with an open model (GPT-OSS-120B); two cheap judges and a trio of three cheap models were statistically no worse than the frontier judges on agreement with expert pass or fail (0.855–0.875), though a fail-everything rule already scores 0.715 and frontier judges kept an edge on ranking. The author states no transfer to judging without a reference [O; other: LLM judges against expert grades on olympiad proofs; CostJudge2026]. Quadrupling one model's reasoning tokens (about 2,400 to 10,400 per judgement) quadrupled cost and left agreement unchanged; for another model, more effort helped [C; CostJudge2026]. In the Open Proof Corpus, judging 292 proofs cost $3.79 to $135.47 by model at 2025 prices, about $0.01 to $0.46 per proof (whether this covers one or five samples is not stated) [O; OPC2026].
- **Today's prices.** Per million tokens, input and output: Claude Opus 5.5 $4 and $20; Sonnet 5.5 $2 and $10; Haiku 5.5 $0.10 and $0.50 (prompts up to 100,000 tokens); Fable 5.2 $8 and $40; cached input reads $0.20 (Opus) and $0.10 (Sonnet); batches at half price, without an answer within a sitting [O; provider's price table, copy of 3 November 2026; AnthropicPrices].
- **Arithmetic for Archē** [I]. Assume a 300-word proof of about 450 tokens (at an assumed 1.5 tokens a word; at 1.33 the cost moves by under a tenth of a cent; revised in round two), a fixed prefix (instructions, rubric, statement, one or two reference proofs) of about 3,000 tokens, and 2,500–10,000 output tokens (borrowed from the olympiad judging above). One judged proof then costs about $0.06–$0.21 with Opus 5.5, $0.03–$0.11 with Sonnet 5.5, $0.002–$0.005 with Haiku 5.5, and $0.13–$0.43 with Fable 5.2. Most practice need not be a typed proof (K10 and the design question on exercises), so assume one to three judged proofs a day: a learner-year then costs about $23–$234 with Opus, $12–$117 with Sonnet, under $1 to $6 with Haiku, and $47–$470 with Fable; three judges for a consensus triple these (up to about $700 with Opus). A live hint turn (4,000–8,000 tokens in, 1,000–5,000 out) costs about $0.04–$0.13 with Opus, $0.02–$0.07 with Sonnet, $0.001–$0.003 with Haiku. Advertised rates for PhD-level proof review of $40–$140 an hour (search snippets only) and 20–25 minutes per grading act (K6) put one expert grading at about $13–$60; about $110 corresponds to double grading with adjudication.
- **Latency** [I]. At the speeds reported for current models (search snippets only, not re-read: about 30–244 tokens a second, 2–18 seconds to the first token), 2,500–10,000 output tokens take about 12 seconds to 6 minutes.
- **Authoring.** Meta FAIR formalised a 500-page graduate textbook into Lean (340 target theorems and definitions, 5,900 declarations) in one week with about 30,000 agents: $430,000 of tokens without caching, an estimated $100,000 with caching, about $300 per target with caching. Agents resolving issues and refactoring during the build used 54% of input tokens, provers 30%, review agents 6%; about half of all input went to agents aborted after early orchestration failures [O; no people studied; TextbookFormal2026]. A research formalisation used about 30 billion tokens across its project workspace, preparatory work included, 90.7% of input served from cache; the proof itself took 63 days [O; MIPstarRE2026]. A cheap model with feedback from Lean proved 86.9% of a 244-theorem competition test set for $1.44 in total [O; other: Lean benchmark; Veritas2026]. No study measured the cost of writing an explanation or an exercise set.
- **Trends.** The price of reaching a fixed benchmark score fell 9× to 900× a year by benchmark (Epoch AI, which excluded reasoning models from its per-token analysis) [O; EpochTrends2025]; a 2026 analysis finds about 5–10× a year for frontier models, while the price of running the frontier rises with model size and reasoning [O; PriceProgress2026]; on AIME 2024 problems the frontier cost of a correct answer halved about every 7.1 months between May 2024 and February 2025 (about 3.2× a year; every 2.6 months, about 24× a year, on MATH-500) [O; no people studied; Erol2025, read in part in round two; annualised by PriceProgress2026] (revised in round two).

**Bears on.** H10, H20, H25, P3, P4, P8; Q93, Q95, Q118, Q136, Q165.

**Against.** Not against P3, but against cost as its reason. What binds is that no judge is shown reliable at upper-undergraduate level (K5). Latency rules out instant feedback, not AI within a sitting.

**Means for Archē.** The choice is not "live AI or none". Authoring-time spending on reference proofs and rubrics is what lets a cheap model judge at use. Feedback that arrives later in the same sitting, while the learner moves on, lies between live judging and an overnight batch [I]. Cost per act can be estimated before launch the way every costed study did it: run each act on 50 to 200 sample units, log tokens, multiply by prices, re-price yearly, and budget in capability tiers and tokens per act rather than dollars [I]. Whether formal and human checking or prose writing dominates the library's cost is unknown: no prose cost was measured; on assumed call counts, prose authoring might cost $3–$50 a unit with Opus 5.5, below the roughly $300 per formalised target above, though a unit need not hold a whole target and the prose figure rests on guessed call counts [I].

**Confidence.** Medium on orders of magnitude. The token counts are borrowed from olympiad judging by other models; no Claude 5.5 model was measured on undergraduate proofs; latency rests on snippets.

### K10. Typed formulas can be checked by rule, with known blind spots

**Found.** STACK, a widely used assessment system, offers a ladder of equivalence tests from identical parse trees to algebraic equivalence (does `simplify(a − b) = 0`?) and equivalence under renaming of up to four variables. Its documentation lists failures: algebraic equivalence cannot establish Cardano's identity (∛(√108+10) − ∛(√108−10) = 2), can fail on floats, and can time out on large exponents; sets of equations are compared only structurally. Property checks are possible through algebraic predicates the author writes [O; no people studied; STACKdocs]. WeBWorK compares a typed formula with the key at five random points in [−2, 2] to a relative tolerance of 10⁻⁴, so an answer that agrees with the key on the sample passes [O; no people studied; WeBWorKsource]. Zero-equivalence is undecidable for expression classes containing exp, sin and absolute value (Richardson's theorem, for classes that also contain the rationals, π and ln 2 and are closed under composition) [T, a proved result; Richardson1968, known only from secondary accounts; flagged] (revised in round two: round one stated it from memory).

**Bears on.** H22, P3; Q76, Q143.

**Means for Archē.** Typed formulas need no live AI, but each item must state which sense of "equal" it checks, and that sense is part of what the item measures. Items whose answer is an object with a property (the case study's "a closed subset of the plane whose projection is not closed") would need a predicate written and tested per item; topological properties of a typed set description may not be decidable by rule at all, so such items may need restricted answer forms or another check [I]. No measured rate of wrong acceptance or rejection on real answers was found.

**Confidence.** High on the mechanisms (documentation and source code).

### K11. Proofs entered in a controlled language can be checked by rule at the introduction-to-proof level, at a cost to the learner

**Found.**

- **Diproche** checks German proofs in a controlled natural language by formalising them and running a prover that accepts only steps elementary enough for the exercise. In a first-semester introduction-to-proof course of 228 prospective school teachers, about 57% (number theory) and 51% (set theory) of sampled attempts were accepted, and a further 16% were flagged for form but might have been accepted by a human corrector. Of 127 respondents, 63% did not find entry easy, 19% said they could often recognise their mistake from the system's message, 73% said they spent more time on proofs because of it (on the authors' split of the six-point scale), and 27% agreed it improved their understanding of proofs (self-report). 62% found Diproche proofs similar to lecture proofs, and the authors judge the standardised language an obstacle but "not an insurmountable one" [O; undergraduates: first-semester prospective school teachers; Carl2022].
- **Waterproof** (a controlled language over the Rocq prover) was optional in two groups of a first-year introductory proof course at Utrecht: of 34 consenting students, 16 did five exercises or more; use faded after week 3, and no exercises were offered in week 4. Its effect on the first quiz grade was positive but not significant (p = 0.10). Active users' paper proofs showed more explicit witnesses and announced cases, which the grading rubric did not register [O; undergraduates; Otte2026].
- **Lean workshops.** At a research-intensive UK university, 18 students who regularly attended voluntary Lean workshops (7 of them interviewed) were compared with 139 who did not; the interviewed attenders wrote proofs with more precise language and more explicit breakdown into subgoals, and the attenders' exam scores were higher, which the authors attribute to extra voluntary mathematics time [O; undergraduates; ThomaIannone2022].
- **Verbose Lean.** Its developer, writing from five years of developing and using the library in teaching, reports that standard Lean syntax "does take time, so this issue prevents using a proof assistant on the side of a regular course with no dedicated time", that the controlled language's design goal "is not to be easier to write, it is to be easier to transfer to paper", and that the main difficulties (formal mindset, finding things in the library, type-theoretic encodings) are not eased by it. A student's "0 < 1" is read in the natural numbers by default [T; other: teacher-developer; Massot2024].
- **Handwriting and speech.** In 2005, 48 students entered short formulas more slowly and with more errors in a menu-based equation editor than by handwriting or speech, but no recogniser ran; school pupils typing linear text into a tutor took about twice as long as with a stylus and learned as much [C; graduate and undergraduate students (split not given), school pupils; Anthony2005, Anthony2007] (revised in round two). On the CROHME 2023 benchmark of single handwritten expressions, the best listed system recognised 82.3% exactly (as reported by another paper) [O; other: benchmark; Seitz2025].

No study compared typed linear notation by fluent adults with the alternatives, and no rule checker was found for proofs beyond the introduction-to-proof level (for example the tube lemma).

**Bears on.** H12, H19, H20, P3; Q93, Q96, Q127.

**Against.** H19's "the interface stays out of the way" for rule-checked proof entry as studied: most respondents in one cohort found it hard to write and its messages hard to use, though the authors call the obstacle surmountable. H20 beyond the introductory level is unevidenced. At Archē's entry level (H12 starts "where proofs begin") rule checking of short proofs works, with the costs above.

**Means for Archē.** Rule-checked proof entry fits P3 and was associated with more explicit proofs on paper, but needs per-area language and prover tuning, per-exercise automation settings (which steps the system fills in), and continuing upkeep of error messages; it is a making cost and a second skill for the learner. Explicitness counts (witnesses introduced, cases announced) are a cheap signal of proof-writing habit that needs no judge of correctness [I]. Photographed handwriting cannot be the only route if the transcription is itself evidence.

**Confidence.** Medium at the introductory level; low beyond it and for this audience.

### K12. Accessibility constrains storage; no study was found of how a blind learner writes a proof

**Found.** MathCAT, a library used in assistive technology including NVDA (through an add-on) and JAWS, produces speech, braille (Nemeth, UEB and others) and navigation from MathML; its README describes no other input [O; no people studied; MathCAT]. A co-designed equation editor (one blind and one sighted researcher) reports that linear read-aloud forces the listener to hold terms in memory [T; other: two co-designers; GeSeo2024]; it also cites reports that JAWS, reading MathML, spoke √(3i) − 2i and √(3i − 2i) identically (known only from GeSeo2024's account). In 2023 one Lean developer called the accessibility of Lean's infoview panel "pretty tragic"; developers disagreed on whether the usual editor was a poor start for blind users, and one noted that Unicode in braille-display software needed checking [T; other: Lean developers; ZulipScreenReaders]. No study was found of how blind mathematicians write proofs, of the accessibility of mathematical diagrams, or of how faithfully LaTeX converts to MathML; the search for these was thin (part of one agent's budget of about 14 searches, three sources read on accessibility), so the absence is weak evidence.

**Bears on.** H10, H19, H20; Q66, Q96, Q127, Q148, Q158 (the last two by inference, added in round two).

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
- **Provenance.** π-Base asks contributors to disclose AI tools used, closes "unedited output of an AI tool" without review, and gives the reason that "tools make different mistakes than humans, so knowing this makes it easier to spot common errors" [T; other: a curated library's written policy; PiBase]. Its policy is "adapted from mathlib's policy" and asks for "a human who understands and can vouch for their work"; K19 reads further written policies (revised in round two).
- **Exercises as items.** Stacks gives exercises (386) and examples (449) the same permanent tags as lemmas [O; StacksTags].

**Bears on.** H4, H5, H6, H8, P5, P8; Q13, Q120, Q121, Q122, Q124, Q133, Q136.

**Against.** P5's "exercises attached to units", in part: Stacks treats exercises and examples as items of their own. P8's premise holds for the Mathlib library proper; alternatives sit in its repository's Archive.

**Means for Archē.** No library read assembles proof variants for each reader, or groups proofs by idea. A structured database of facts about products would go beyond anything found (Q133). π-Base's rule "store only what cannot be derived" doubles as a gate against duplicates. Provenance should be recorded on every unit even if it is not shown, since a curated library finds it useful to reviewers. An alternative proof could be offered to Mathlib's Archive as well as kept in Archē's own project.

**Confidence.** Medium: one page or one example in several places; the π-Base counts are machine counts.

## 3. A proposed ruling on what each content state may claim

*Superseded in round two by the revised ruling in R2.4 (revised in round two). The round-one text is kept below for the record.*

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
| Q42 does state gate reach | in part | Sizes the risk only: single model generations on curated hard problems failed experts 32% pooled (14–55% by model); with an AI judge's pass on top, about 1 in 6 passed proofs would still be flawed at that base rate. Round two: a claim whose sentence-match is unchecked says so in plain words, since unmarked items were read as validated when others carried warnings (lay adults); whether it may unlock stays the owner's (revised in round two). | K5, K8, K17, R2.4 |
| Q66 figures and their non-visual form | in part | Formulas need MathML-level structure for assistive tools; nothing read on figures or interactive pieces. | K12 |
| Q71 trusting generated items and keys | in part | Machine hints failed 25–47%; majority voting checks the answer only; single solutions with right answers had wrong steps in 3.5–51.8%. | K7 |
| Q76 checking a typed formula | in part | CAS tests and sampling, each with documented blind spots; each item must state its sense of equality; property items may need restricted answer forms. | K10 |
| **Q93** who judges a written answer | in part | Entry: rule-checked controlled languages work for introductory proofs only. Cost: cents or less. Reliability: lenient at upper-undergraduate level, near expert agreement at competition level; harsher than teaching assistants in one small course study (o3-mini, 30 submissions). Latency: about 12 s to 6 min. What blocks is reliability, which #12 owns, and the owner's ruling on P3. | K5, K9, K11 |
| **Q95** recognising techniques in a typed proof | in part | No study measured technique recognition. Option (d) fails as stated: a formal check does not identify the technique or proof used. Option (a): AI verifiers locate errors far less well than they judge whole proofs (70.6 against 89.7 balanced accuracy), and graders at a lenient mark accepted 13 of 16 fatal-or-gap edits combined (abstract only; no split by type). A tagging call would cost cents. | K3, K5, K9 |
| Q96 how a learner writes mathematics | in part | Handwriting beat a menu editor without recognition; recognition of single expressions about 82%; controlled-language entry is checkable but hard to write; nothing on fluent typed notation by adults. | K11, K12 |
| Q98 what a passing Lean item shows | in part | Only that the statement is provable from what was available. Axioms can be restricted; named lemmas can be detected in the proof term (buildable, not built); the method cannot be certified, since lemmas can be re-proved inline (inference). | K2, K3 |
| **Q99** sentence matches formal statement | in part | Every measured check errs: back-translation passed about a third unfaithful; a two-judge criterion agreed 91.5% with humans (about 4% of its acceptances unfaithful by majority, 26–30% not confirmed faithful if every reviewer must agree); machine equivalence against a human-verified reference 98–100% precise at 31–48% recall; single Lean experts right on 78–84% of synthetic pairs (kappa 0.49; accept-side error not reported); review by people, models and provers left at least 14 of 100 sampled solved statements unfaithful. The claim carries its check's accept-side error or "unmeasured" (revised in round two). | K1, K16, R2.4 |
| **Q100** what human review covers | in part | Review varies from line by line to plausibility (interviews describe selective reading; self-reports are split); no error rate for mathematical review was found; a sampled review is a batch claim (inference; no evidence bears on it). R2.5 lists, per state, the mechanical, measured and human checks it requires, for the synthesis to set against the budget; no budget is estimated (revised in round two). | K6, K15, R2.4, R2.5 |
| Q101 state per unit or per claim | in part | Per claim, now supported by observations in D and E (D5, E4) and by the inferences of H and M (AI24, AI26, M3): each claim carries its check, standard, error and what it did not check; "proved" splits into locally and over all ancestors (revised in round two). | K1, K2, K8, K16, R2.4 |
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
| Q126 recourse when a check rejects a correct answer | in part | Seven AI judges failed 2.5–12.3% of expert-passed proofs on an expert rubric and 3.4–16.1% on a course-specific rubric (the authors' primary judge 8.8% and 11.0%; the judge with the highest agreement 5.2% and 7.7%) and, in one course study, penalised unfamiliar approaches; a recourse path is needed; nothing on learners' flags (revised in round two: the range is now sourced and "most accurate" corrected). | K5 |
| Q127 does a learner write Lean | in part | Voluntary uptake low; full Lean needs dedicated hours by a teacher-developer's account; controlled language is designed to ease transfer to paper, and one self-selected study found more explicit proofs; Lean's editor panel was judged poorly accessible by one developer in 2023. | K11, K12 |
| Q131 upstream more general than taught | in part | Mathlib prefers the general form; Archē's own restatement can be proved from upstream and checked for equivalence, then re-built at upgrades. | K1, K3, K4 |
| Q133 structured facts | answers | The nearest database holds properties of single objects and implications between them; products only in prose. Option (c) exists and shows its limit. | K14 |
| Q135 what goes stale after a change | in part | A permanent tag's definition was reworded once under three "changed the statement" events that the history does not separate; reference graphs miss implicit users. | K13 |
| Q136 who writes the units | in part | Model-written proofs and keys fail at measured rates; in one agentic build, refactoring and repair agents used more tokens than provers; a curated library requires a human to vouch. | K5, K7, K9, K14 |
| Q137 what "reviewed" claims about the reviewer | in part | Referees check where they know the difficulty lies (interviews); QEDBench matched experts to problems "strictly within their publication domains" (QEDBench2026, read in part in round two); research area predicted the standard mathematicians applied to one contested proof (applied against pure). Supports recording the reviewer's declared area; "reviewed only within declared areas" rests on interviewees' accounts and a proposal (inference; revised in round two). | K6, K15 |
| Q143 recording how an answer was judged | in part | Judges err in different directions by field and population; a green mark on a learner's own translated step masked misreadings, so the record shows what was proved (inference, revised in round two). | K5, K8, K10, K16 |
| Q144 recording what was shown | does not bear | — | — |
| Q148 keeping a learner's writing | in part (inference only) | Keeping the text lets it be re-judged as judges drift (K5) and re-shown accessibly if its formulas are stored as structure (K12); a photographed answer needs its transcription kept (K11). No K source studied the question (revised in round two). | K5, K11, K12 |
| Q153 references to the unwritten | in part | Precedents for each option: π-Base forbids dangling references; Mathlib's lists hold empty entries checked once filled; blueprints mark "not ready". | K13 |
| Q158 linear or outline display | in part (inference only, accessibility) | Linear read-aloud of formulas burdens a blind listener's memory (two co-designers' testimony, formulas only); storing proofs with explicit structure keeps an outline view possible for screen-reader navigation. Nothing on which display helps learners (revised in round two). | K12 |
| Q164 second agent standing in for review | in part | Against an unmeasured stand-in: errors correlate across models, even across providers for strong models; a grader quoted a planted flaw and passed it (compatible with its rubric). A model's verdict, flag or issue list comes only after the human's own verdict, which is kept: outside mathematics, a machine output shown first narrowed attention and pulled verdicts, though no study isolates deciding first as the remedy (revised in round two). | K5, K6, K8, K18 |
| Q165 what AI may cost | in part | Orders of magnitude per act and per unit, and a method to estimate them before use. | K9 |

## 5. What was left out, and follow-ups

**Not covered or not read.** The official CROHME 2023 report; any accuracy figure for transcribing photographed handwritten proofs; usability studies of formula editors for adults; Lurch, Naproche, Edukera and the 2025 survey of proof assistants in teaching; Nemeth against UEB braille for advanced mathematics, diagram accessibility, and LaTeX-to-MathML fidelity; the blueprints of the large Lean projects; FormalMATH, PutnamBench and miniF2F corrections; Barkallah et al. 2026 (arXiv 2605.20531), described in a search snippet as a benchmark of arXiv proofs with author-corrected errors, possibly the best next measurement on mostly-correct material; the published compute of AlphaProof, Kimina and DeepSeek-Prover; ProofBench's costs; Inglis et al. 2013 in full (closed access; read in full from the author manuscript in round two); LMFDB's and OEIS's identifier policies; the Stacks style guide; and the pipeline half of Q105 (what "in Archē's own words" requires of authoring: clean-room writing, paraphrase and overlap detection), which no agent searched.

**Proposed follow-ups**, each small enough for one session or one prototype:

1. *Miss-rate audit.* On 50 finished units, measure each check's catch rate (AI judge by family, a second agent, a person) both by expert re-grading of a random sample and by planted fatal, gap and harmless edits, per field and per kind of content (K5, K8).
2. *Fidelity pilot.* Formalise 20 Archē statements twice independently, prove equivalence by machine, have a person read every unresolved pair and a sample of agreeing ones, and record the shared-error rate and human minutes (K1).
3. *Judging pilot.* Run 50–200 undergraduate proofs through Haiku, Sonnet and Opus 5.5, with and without a reference proof, logging tokens, latency and agreement with two human graders (K5, K9).
4. *Step-alignment pilot.* Formalise the case study's three proofs of the product theorem step-aligned in Mathlib topology; measure effort and fragility at one upgrade (K3, K4).
5. *Accessibility check.* Convert a sample unit to MathML and test it with MathCAT and a screen reader; seek a blind mathematician's account of writing proofs (K12).
6. *Upgrade cost.* Keep a small Archē Lean project on a moving Mathlib for three months and log hours (K4).
7. *Own words.* Survey clean-room authoring and overlap detection for the pipeline half of Q105.
8. *Blind-first review* (added in round two). On 30 units with planted errors, compare a reviewer who records a verdict before seeing a model's issue list with one who sees it first; log catches, time and how often the list changes the verdict (K18).
9. *Fidelity standard* (added in round two). Write the house standard for "matches this sentence" (whether a true generalisation matches; which conditions a sentence must state) and measure two readers' agreement under it on 50 pairs (K16).

## 6. What the findings say about each hypothesis

Only hypotheses the findings bear on are listed.

| Hypothesis | Verdict from this field |
|---|---|
| H4 kinds of unit | Sharpened: libraries tag exercises and examples as items; formal units split one textbook statement into several (K13, K14). |
| H5 many proofs | Possible, not practised: libraries keep alternatives as separate items, ungrouped (K14). |
| H6 a proof's idea and packaging | No check identifies a proof's idea; libraries read never group proofs by idea (K3, K14). |
| H8 who produced it does not matter | Against in part as a description of practice in Mathlib's lineage, OEIS and Wikipedia, which treat machine-written work differently, never more leniently; OEIS asks formal verification of one kind of machine-assisted proof; five texts (arXiv and four publishers) keep one standard with disclosure, as H8 does (testimony). It can stand as Archē's policy with provenance recorded; whether the admitting check depends on provenance is K's inference and the owner's ruling (K14, K19; revised in round two). |
| H10 git, validated, checked against Lean, reviewed | Sharpened and partly against: "checked against Lean" certifies a formal statement, not the sentence (K1, K2, K16); "reviewed" must say who, in what area, against which standard and how far, with its error unmeasured (K15); formulas should be stored as structure for accessibility (K12) (revised in round two). |
| H11 source universe and fallback | Sharpened: Mathlib's statements bring its cut, generality and churn (K4, K13). Its "no drafted canon" meets a precedent: the largest formal library steers part of its build by a to-do list drawn from a national syllabus (K13). |
| H12 where Archē starts | Rule checkers of proofs work at this entry level (introduction to proof) and nowhere beyond it in what was read (K11). |
| H17 progress on connections | How learner records follow a split unit is untested anywhere read (K13). |
| H19 the interface stays out of the way | Against for rule-checked proof entry as studied, in one cohort of first-semester prospective school teachers and one optional first-year group (K11); Lean's editor panel was judged poorly accessible by one developer (K12; added in round two). |
| H20 the system checks a typed proof | Not supported beyond introductory proofs: no reliable judge at upper-undergraduate level (K5, K11); a formal check does not recognise which technique or proof was used (K3); cost is not the obstacle (K9). |
| H22 a faithful profile | Each way of judging carries its own bias, which the evidence record should name (K5, K10). |
| H25 AI at cost | Sized, not settled: an at-cost charge for judged proofs would be under $1 to about $234 a learner-year on Claude 5.5 models (one to three a day), up to about $700 with three-judge consensus, plus hints (K9). |
| P3 no live AI in an ordinary sitting | Cost does not require it; reliability is the real limit and latency rules out instant feedback; authoring-time references make cheap judging at use possible (K9). |
| P4 three content states | Against as three words. Round two revises the ruling: a state per claim, each naming its check, standard, error or "unmeasured", and what it did not check (K8, K15–K18, R2.4; revised in round two). |
| P5 one thing of one kind | Partly against a flat library: libraries give parts of units and exercises their own addresses (K13, K14). |
| P6 checkable reasons | Hand-written dependency lists go unchecked; derived ones are formal dependencies, not taught prerequisites (K3, K13). |
| P8 Archē's own Lean for alternative proofs | Supported in need (K3); its premise holds for the Mathlib library proper (K14). |
| P9 gaps set the build order | Real libraries also build from drafted to-do lists (K13); nothing on which order works better. |

## Follow-up (round two): what each content state may claim

*Ticket #24, follow-up 1 of the first synthesis. Written on 1 December 2026. It replaces the provisional ruling of section 3.*

### R2.1 The question, and the answer in brief

The first synthesis asked field K to reconcile section 3's provisional ruling with the reports merged after K's base. These are D (philosophy of practice), H (AI in learning), the design question on judging proofs (#12), and E (formal knowledge) and M (formal to informal) where they bear on it. For each state, the follow-up asks what it may claim, what it must say it did not check, on what evidence, and which human or measured checks it requires. It also asks two further questions: do machine checks come before human review, and may the standard of the check that admits a proof depend on its recorded provenance (H8)?

Five readers re-read the other fields' findings and, where they could download them, the sources behind those findings. Section R2.8 gives how each was read.

**Answer in brief.**

1. **No state is a badge on a unit.** Each claim a unit makes carries its own state (R2.4). Each state names its check, the standard the check used, that check's error on similar material or "error unmeasured", and what was not checked. This was the round-one ruling, and the observations in D5 and E4 support it, with the inferences of AI24, AI26, F10, E18, E19, M2 and M3 pointing the same way. Nothing read goes against it. *Medium; no study tested a state display with learners.*
2. **The new state words.** "Machine-checked" splits further than round one had it: stated, proved locally, and proved over all ancestors. The last is computed from the formal side by a comparator pass (K2), not from hand-set marks (E4). "Formal statement matches this sentence" is a separate claim, earned by a named person or a named machine screen. Each carries its check's accept-side error or "unmeasured". No source reports that error for a person's reading, so a person's reading carries "unmeasured" (K16). Which checks suffice is left to the owner. "Reviewed by a human" must say who read it, in what area, against which written standard and background, and how far. It must also say that its error is unmeasured (K15).
3. **Each state lists what it did not check, in plain words.** In the one large controlled test, a sentence saying that something had not been done moved credibility as much as a full explanation of the process. Whether it does more than a bare label is untested (K17). Every claim also carries an explicit state, including "not checked". When some items carried warnings, readers took untagged ones as validated, and adding verification tags to some items removed that ambiguity (K17). *Low to medium; lay adults and credibility only.*
4. **Order.** Hard certificates (build, comparator, prover disproof) run before a person: a failure removes the item, and a pass reveals nothing a reviewer could anchor on. Model screens only route items, and a flag is itself a verdict. So flagged items reach the person mixed with unflagged ones, unmarked. The person records a verdict before seeing any machine verdict, flag or issue list for the unit, and both verdicts are kept (K18). The order of checks is K's inference from cost; no study compared orders. Controlled studies outside mathematics found that a machine output shown first narrowed what reviewers looked at and pulled their verdicts towards it. One such study found no loss of catches, though, and no study isolated deciding first as a remedy. *Low; no study in mathematics.*
5. **Provenance.** As forecast, the clause comes back as K's own inference [I] and needs the owner ruling named in H8's settle_by. The forecast's premise was wrong, though. Reading found twelve written policy texts from eight bodies or lineages, plus a community recommendation, not one.
   - Six texts, in three lineages (Mathlib's, OEIS, Wikipedia), treat machine-written work differently: by triage, closure without review, prohibition, or, at OEIS, formal verification for one kind of proof. None is more lenient.
   - Five texts (arXiv and four publishers) keep one standard and only ask for disclosure, as H8 does.
   - All of this is testimony. No study measured whether a provenance-dependent standard changes error rates (K19).

   K proposes one admitting check for every author and never a model reading alone, with provenance recorded and shown beside the checks. *Medium on what the policies say; low on the clause.*
6. **For the review budget (Q100).** R2.5 lists, per state, the mechanical checks (no person), the measured checks (which give the state an error figure) and the human checks per unit. It estimates no budget.

### R2.2 What the other fields' findings add

Each line names the finding used and how the round-two readers stand on it.

- **D: D5.** The kernel certifies a "thin" reading: some derivation of the formal statement exists. D5's audit case shows that fidelity review errs. A reader re-checked it this session against the audit's text (Ammanamanchi and others 2026, our Faults2026, a peer-reviewed ICML paper). D's check refutes the audit's *reason* ("finite-dimensionality ... is required for the theorem to hold"), not necessarily its *verdict*. The Lean statement still drops a hypothesis the sentence states, and under a strict standard a true generalisation counts as a mismatch. [I; one case; Faults2026 Figure 2 and appendix B.1.3, read in part] So the house standard must say whether a true generalisation "matches".
- **D: D16, D17, D18.** Used for "reviewed by a human"; see K15. D16's three sources agree that refereeing varies. The interviews describe selective reading; the self-reports are split.
- **H: AI17, AI24, AI25, AI26, AI27.** Used for labels (K17), ordering (K18) and provenance (K19). Two corrections. Wingen 2022's figures were misattributed in the synthesis's working hypothesis (K17). AI27's account of Flores-Cruz 2026 omits that slower reading raised hit rates through a more liberal bias, not better discrimination (abstract, read this session).
- **#12: F6, F10, F11.** F6 shows that experts differ in standard on contested proofs, and that under written rules most remaining disagreements were missed errors. F10 shows that a formal pass guards against false passes for the formal statement only. F11 shows that translating a learner's prose into Lean passed no proof with a wrong step in one classroom trial, but rested on the translation, which errs. All three are used in K15, K16 and R2.4.
- **E: E4, E18, E19.** E4 splits "checked against Lean" by statement and proof, local and over ancestors, and shows that hand-kept marks diverge from the formal side. E19's figures were checked against the primary texts this session: they hold, with corrections in K16.
- **M: M2, M3.** A sentence generated from the formal statement moves the error rather than removing it (M2). Under a green mark on their own proof steps, students of an advanced undergraduate linear-algebra course (23; 14 computer-science majors) missed three unfaithful claims (M3). Both are used in K16 and K17.
- **F: LS8.** Reference projects use more than three editorial states and publish incomplete units under visible labels (ProofWiki, Arbital, the Tricki). This is a precedent for many visible states, not evidence on how readers take them.
- **J: J10.** Experts deferred to wrong machine advice. This bears on what a reviewer sees before judging (K18). It does not bear on whether a machine-*written* unit needs a stricter bar (K19).
- **B: B8.** Mathematicians split on validity and on acceptable gaps, so "reviewed" must say against what (K15). One wording should be corrected: B8 says one of the 29 who accepted the proof "changed verdict" when shown the objection. Inglis and others asked whether the objection "on its own" made the proof invalid, and asked nobody to re-rate it (manuscript 4.2, 5.3, Table 2; read in full this session). B8's wording follows the authors' own gloss ("we would have expected them to change their minds ... only one participant did so"). #12 already made this correction (its A3-14).

### R2.3 New findings K15 to K19

#### K15. "Reviewed by a human" varies from line-by-line reading to a plausibility check; it can say who read what, against which standard and how far, and no error rate for it was found

**Found.**

- **Interviews describe selective reading.** In Greiffenhagen's interviews, editors and referees describe reading selectively in practice. Referees check "key places" and do a "'plausibility check', 'with the hope to catch mistakes'"; the editors' ideal is often "checking every line, but in practice ..." [T, interviewees' accounts; mathematicians (87 editors) and 8 publishers' staff; Greiffenhagen2024, read in part]. The referee reports themselves range from "I can certify that, indeed, everything is correct" to "I did not check everything in detail" [O; more than 100 referee reports; Greiffenhagen2024].
- **Editors' opinions are split.** Of 11 editors who answered a questionnaire, 6 said a referee should check all proofs in detail and 5 said some. They estimated that 52.3% of referees check correctness well [T, editors' opinions and estimates; mathematicians, 13 of 27 editors asked; Geist2010, read in part].
- **Self-reports are split too.** A self-report survey (refereeing section N = 54 of 118) asked whether, once referees understand a proof's main idea and think it correct, it is not uncommon for them to skip checking every line. 35% agreed and 52% disagreed, which is not significant at the authors' threshold. 93% said they skim first, and 43% that examples give them enough confidence to assume a claim and read on. The authors read their data as support for the view that "some referees check line by line, but many do not" [T, self-report; mathematicians including doctoral students; MejiaRamosWeber2014, read in full except references]. In a survey of 243 Oberwolfach participants, step-by-step checking was highly endorsed as a criterion for accepting a proof [T, self-report; mathematicians; DreherHeinze2018, known only from D's account in D17].
- **Where the sources agree and differ.** All describe variable practice. The interviews describe selective reading as normal. The self-reports are split on skipping lines, and one survey highly endorses step-by-step checking. One possible reconciliation is that technical checking is handed to "younger people [who] tend to write much more thorough referee reports" (Greiffenhagen2024) [I]. D16's three data sets are independent. Two of their author groups also wrote other sources used here: Löwe wrote Lowe2022, and Weber and Mejía-Ramos wrote Inglis2013. K6's round-one headline rested on the interviews only and is revised.
- **A written standard needs content; the reviewer's area bears on the standard applied.** In Inglis and others 2013, 109 research-active mathematicians, 56 of them doctoral students, were told the proof was "of the type that might be submitted to a recreational mathematics journal such as The Mathematical Gazette". They still split 29 valid to 80 invalid. Applied mathematicians accepted it more often than pure ones (12 of 24 against 13 of 77; p = .002, and p = .011 with doctoral students removed). A pilot of 111 US mathematicians showed the same pattern (77% invalid; p = .005 for area). [O; mathematicians including doctoral students; judgement task on one contested proof; Inglis2013, read in full] The study had no key, so it gives no error rate. Its authors read the split as a difference of standard, not missed errors, while conceding that commitment to a first answer may explain part of it.
- **Under written rules, most remaining disagreements were missed errors.** Thirteen expert judges agreed on 90.4% of double-graded machine-written competition proofs, and the authors say most disagreements came from one judge overlooking an error. No study compared agreement with and without such rules [O; other: expert judges of competition proofs; #12: F6, from OPC2026, read in part by #12 and by K]. On typical proofs mathematicians may agree far more. Nearly 100 agreed above 98% on two textbook proofs (accepted) and an argument from examples (rejected), though they split on a computer-assisted and a visual proof [O; mathematicians; WeberCzocher2019, known only from #12's account and a search snippet; flagged].
- **Error of human review.** No measured error rate of mathematical review was found in the sources read [I]. Löwe notes that even the base rate of fundamentally flawed submissions has no data [T; Lowe2022, read in part, section 4.2]. The measured figures are agreement among experts, not accuracy (above). The one detection figure is from medicine: reviewers found on average 2.58 of 9 planted major errors in the first test paper, before training [O; other: medical-journal reviewers; Schroter2008, known only from D's and H's accounts, both of the abstract; two downloads failed this session]. On fidelity, single Lean experts were 78–84% accurate on a balanced synthetic set (K16).
- **Typed omissions and public coverage.** These are proposals, not tested. Authors would mark each omitted step as trivial, done elsewhere, or done but left out. Reviewers would make public which steps they checked and which they could not, "for example due to his/her area of expertise" [T; FransKosolosky2014, read in part (section 4.1); D: D18].

**Bears on.** P4, H8, H10, H20; Q63, Q100, Q116, Q137.

**Against.** The working hypothesis that "on contested proofs there is one judgement-task study, Inglis 2013 ... read in part only by B". There are at least three such studies with mathematicians, plus the pilot of 111:
- Weber 2008 (n = 8);
- Inglis and Alcock 2012 (n = 12; known only from #12's F6 and Inglis2013's account);
- Inglis 2013 (n = 109).

#12 had read Inglis 2013 in full, and so has this session; H also cites it (its AI22). K6's round-one wording ("a survey of 109 research mathematicians") was wrong and is corrected.

**Means for Archē.** "Reviewed by a human" may claim that:
- a named reader, in a declared area, read the unit;
- the reading was against a written, versioned house standard and the unit's declared background;
- it covered the parts and used the methods recorded (line by line; key places, named; examples; plausibility; skim for structure);
- it found no error.

It must say what was not read, that omissions not typed by the writer were not checked, and "error of this review unmeasured" until Archē measures it on its own units [I, from the O and T above]. Naming a level or a venue is not a standard (Inglis2013). A unit beyond any available reviewer's area stays below this state; this rests on the interviewees' accounts of expertise and on Frans and Kosolosky's proposal [I].

**Confidence.** High that review varies and that its depth must be recorded: four data sets, all on mathematicians. Medium that a written standard reduces disagreement: competition proofs only, no comparison. No error rate was found for human review of expository units at Archē's level.

#### K16. Every machine-checked claim has a different strength; what a fidelity claim must carry is the accept-side error of its check

**Found.**

- **"Proved" has two strengths.** Blueprints mark a proof "locally complete" while a lemma it rests on is not. Their "fully proved" mark is an AND over hand-set marks of the *declared* ancestors. Regenerating five projects' blueprints found discrepancies of four kinds between hand-kept and formal data, one example of each and no counts [O and T; no people studied; E: E4, from LeanBlueprint, plastexdepgraph, Tao2023PFR and Zhu2026, known only from E's account]. Lean's axiom listing and comparator are computed from the formal side, and an incomplete proof anywhere below shows `sorryAx` (K2) [T; lean-validating].
- **The figures of E19 hold, with corrections** [O; other: model judges, metrics and translators scored against expert labels, and in two sources the experts themselves; no learners; the readings are this session's]:
  - *Single model judges* were 77.2–85.8% accurate on 859 competition and textbook-exercise items labelled by six senior doctoral candidates (two labels and an adjudicator). The paper (ReForm) is peer-reviewed at ICLR 2026, not a preprint. Accuracy is not the share of accepted statements that are wrong. The same table gives precision of 75.5–88.9%. If "positive" means judged faithful, which the paper does not state, then 11–25% of the statements each judge accepted were unfaithful (our arithmetic) [ReForm2025, read in part].
  - *Medallist-level experts* rejected 27.9% of statements that every model judge had passed and a disproof filter had not refuted. The material ran from olympiad to undergraduate theorems, not competition statements only. The experts' verdicts were not themselves checked [FormalMATH2025, preprint, read in part].
  - *Equivalence to a reference.* BEqL had precision 100% and recall 30.9%, and BEq+ 98.0% and 48.3%, on 3,752 pairs labelled by one annotator. Recall fell to 29.6% on long statements. The check judges only "equivalent to reference R", with about 2% of its "equivalent" verdicts wrong, and a vacuous derivation can pass. The figure E19 gives as "67–73% on its authors' own sample" is the recall reported by BEq's original authors on 200 samples [Poiroux2025, EMNLP 2025, read in part].
  - *Two model judges both scoring 9/10 or more* accepted 46 and 70 outputs in two audits. By majority of graduate-trained reviewers, 2 of the 46 were unfaithful, and 3 of the 70 by one reviewer, who also collected the statements: about 4%. If every reviewer must agree that an output is faithful, 26–30% were not confirmed faithful, and a later Lean check moved one more of them to unfaithful (3 of 46). The reviewers agreed at kappa 0.12–0.27 on the outputs the criterion rejected, and their majority accepted at least three outputs Lean showed unfaithful [BeyondComp2026, preprint, read in part; university textbook statements in algebra, analysis and topology, the material nearest Archē's level].
  - *Human experts* (other: Lean experts, three listed) were right on 83.75%, 77.5% and 77.5% of 80 balanced items whose misalignments were made synthetically (Fleiss' kappa 0.49, about 2.25 minutes an item). Their accept-side error was not reported. The "aligned" items were original benchmark statements, which other audits find partly wrong, so some of the measured expert error may be error in the key [FormalAlign2024, ICLR 2025, arXiv version 1 read in part].
  - *Review by people, models and provers together* left at least 14 of 100 sampled solved statements unfaithful (7 minor shifts, 4 unprovable as stated, 3 weakened). The sample held 50 solved research statements, 34 tests, 9 API lemmas and 7 textbook statements, and the review process changed over time, with AI review added increasingly [FormalConj2026, read in part; E18 calls the set research statements].
- **Generated sentences and green marks.** On 40 filtered random Mathlib statements, raters called 0.575 of model renderings a success; across all 60 statements rated, the four raters agreed only fairly (kappa 0.373) [O; other: Lean experts; FormL4, known only from M's account in M2]. Under a green mark on their own steps, students of an advanced undergraduate linear-algebra course (23; 14 computer-science majors) missed three unfaithful claims [O; other: students of one course, mostly undergraduates; M: M3 and #12: F11, from LeanSide2026, known only from their accounts and from search hits in this session's download].
- **A formal pass on a learner's work** guards against false passes for the formal statement only. It does not show the learner can write the proof on paper (#12: F10).

**Bears on.** P4, H10, H20, H8; Q98, Q99, Q101, Q164.

**Against.** The working hypothesis's "they are preprints": ReForm (ICLR 2026) and Poiroux (EMNLP 2025) are peer-reviewed, as are FormalAlign (ICLR 2025) and the audit Faults2026 (ICML 2026), though peer review does not validate their labels. Also against round one's section 3, which let a person's reading earn "matches this sentence" without an error figure: single experts were 78–84% accurate on a synthetic test set, and no source reports their accept-side error.

**Means for Archē.** See R2.4's table. The figure a fidelity claim carries is the share of *passed* statements that are unfaithful, measured on similar material against a stated reference, with that reference's own reliability. Benchmark accuracy is not that figure [I]. No accept-side error of a fidelity check exists for Archē's own case, writing a sentence for a learner against a formal statement that already exists (E: E18, M: M2). So the honest default is "error unmeasured", until Archē re-reads a sample of passed pairs.

**Confidence.** High on what each check certifies (documentation and code). Medium on the error figures: competition and textbook statements, 2024–2026 models, labels by small expert groups.

#### K17. What readers take from marks: a mark can be read as covering more than it does, unmarked items read as validated when others carry warnings, and one sentence on what was not done moved credibility as much as a full explanation

**Found.**

- **Wingen 2022, settled from the paper.** The outcome in every study was the rated credibility of true findings, not checking or accuracy [C; other: lay adults: German students and social-media volunteers, US MTurk workers; Wingen2022, read in part (abstract, studies 1–5, general discussion)].
  - With *no* information, the bare words "preprint" and "peer-reviewed journal article" made little difference: d = 0.18 (n = 204) and 0.14 (n = 466), both not significant. Equivalence tests bounded the effects as small to medium (study 1) and small (study 2).
  - In the large US study (n = 727), one sentence saying that preprints are not peer reviewed gave d = 0.21 (p = .044), which the authors call unexpected. Full explanations of peer review gave d = 0.25 and 0.33. The three arms did not differ on credibility (all d < .10 between them). The explanations added effects on perceived quality control and adherence to publication standards.
  - The d = 0.70 comes from a separate German student study of 113.
  - So the synthesis's working hypothesis, which put d = 0.14–0.18 under "minimal information", is wrong: those figures were measured with no information at all. Within the large study, the one sentence moved credibility as much as a full explanation. Every arm of that study said the preprints were not peer reviewed, and it had no bare-label arm. Study 2's interval (−0.04 to 0.32) includes 0.21. Whether the sentence does more than a bare label is therefore untested.
- **Scope of a mark** [O; other: password-manager users, 10 in a formative study; Carreira2025, read in part]. Of 10 users, 3 took a "formally verified" icon, placed on four features, to mean the whole product was verified ("I saw the icon in several places"). 5 of the 10 read it as a security claim. An explanation was available in the interface. In the same paper's survey, 76.5% of 200 agreed that a fictitious certification mattered.
- **Unmarked items when others carry warnings** [C; other: US online adults; Pennycook2020, abstract only; flagged]. When some false headlines were tagged with warnings, "false headlines that fail to get tagged are considered validated". Adding verification tags to some true headlines "removes the ambiguity" and removed the effect. No arm used positive marks only, the case nearest a library state display.
- **Provenance words** [C; other: US and UK online adults, N = 4,976; Altay2024, abstract only this session, read in part by H]. Readers believed headlines labelled AI-generated less, whether true or human-made, because they assumed "full AI automation"; the authors write that "effective deployment of labels requires transparency regarding their meaning". That readers took the label as a claim that nobody checked is K's reading [I]. In another study, a label saying an argued message was written by AI did not change judgements of its accuracy [C; Gallegos2026, known only from H's account in AI26, abstract only].
- **Mathematics readers.**
  - In LeanSide, students of an advanced undergraduate linear-algebra course (23 analysed: 21 undergraduates; 14 of the 23 computer-science majors) missed three unfaithful claims under a green mark on their own steps (M: M3).
  - In Ayers 2021, 11 Cambridge mathematics undergraduates and postgraduates were reminded that the Lean proof was kernel-checked, yet were not more confident in it, and three said Lean "might have bugs". Syntax and ceiling effects confound this [O; other: mathematics students; Ayers2021, read in part (chapter 6)].
  - So the working hypothesis's "none of these sources is on mathematics learners" needs correcting. No study, however, used a library's state label, or the fixed audience.
- **Checking under a label.** No study measured how closely anyone checks under a positive label (H: AI26). The one detection study found that a human, AI or no-author label did not change hit rates, sensitivity or bias on expository text [C; population not stated in the abstract; FloresCruz2026, abstract only].

**Bears on.** P4, H8, H10, H22; Q42, Q101, Q143.

**Means for Archē.** Each claim carries an explicit state, including "not checked", so that no item's state is left to inference. Its line says in plain words what was not checked. A mark sits on the claim it certifies and is never repeated across a unit as a badge. Provenance, if shown, sits beside the checks done. [I, from C and O on lay adults and on one group of students in a linear-algebra course]

**Confidence.** Low that readers over-read a positive mark (one formative study, n = 10). Medium, where some items carry warnings, that unmarked items are read as validated (one large controlled study, abstract only). Medium that a sentence on what was not done moves credibility as much as an explanation (one large controlled study). Low on transfer to mathematics learners and the fixed audience.

#### K18. Machine checks before a person, but the person judges before seeing a machine verdict

**Found.** No study compared the order of machine and human checks in mathematics. Outside it:

- **Reviewing a machine draft anchors.** Professional developers given a model review that already covered 42% of injected issues found a median 50%, the same as when reviewing from scratch. They "tended to focus on the code locations already provided" and saved no time [C; other: 29 professional developers; Tufano2024, read in part this session]. Each parser scored better on the gold standard made by reviewing its own output. Judges who had not annotated or reviewed the sentence preferred the human-based gold on 56.7–64.3% of disagreements (one comparison not significant) and on 73.8–85.4% where the parsers disagreed. Where the two parsers agreed, the reviewed gold showed "no clear disadvantage", and the authors suggest using such agreement to save time [C; other: five trained student annotators, syntactic annotation; Berzak2016, read in part this session; round one had it as an abstract only].
- **Experts defer.** Radiologists of every experience level were correct on 79.7–82.3% of cases when a purported AI was right and on 19.8–45.5% when it was wrong [C; other: 27 radiologists; Dratsch2023, abstract only; J: J10]. Automation bias "cannot be prevented by training or instructions" [review; Parasuraman2010, abstract only].
- **Deciding first** was one of three "cognitive forcing" designs that together reduced over-reliance without removing it. It was not isolated from the other two [C; other: 199 online adults (MTurk); Bucinca2021, read in part].
- **Primed second checks.** In a children's hospital, of 3,563 administrations where double-checking was mandated, 92.5% had primed double checks, 1.0% independent ones and 6.5% none or incomplete. Primed double-checking conferred no benefit over a single check, though where double-checking was voluntary but done, errors were less likely [O; other: 298 nurses, 5,140 doses; Westbrook2021, abstract only]. A systematic review of 13 studies found "insufficient evidence" that double checking lowers error. Only three studies said how independent and primed checks were told apart, and in one simulation independent checks found errors more often [O; other: hospital medication studies; Koyama2020, read in part this session].
- **A stronger machine critic adds catches.** Human-machine teams caught "similar numbers of bugs to LLM critics while hallucinating less" [C/O; other: paid contractors; McAleese2024, read in part].
- **In mathematics,** Open Proof Corpus graders later saw a model's list of possible issues, with no verdict, and reported that it helped. The check that no bias was introduced was a before-and-after comparison, and the authors still left the summaries out of some experiments "to avoid any form of compounding bias" [T and O; other: former olympiad participants; OPC2026, read in part].
- **Screens before a person** are the pipeline that formal-benchmark auditors recommend: static checkers and a high-recall model screen, with "human review ... the gold standard for final adjudication" [O and T; Faults2026; K1].

**Bears on.** P4, H8, H10, H19, H20; Q100, Q164.

**Means for Archē** [I]. Pipeline order: hard certificates (build, comparator, prover proof and disproof attempts, test lemmas) run first. They remove failing items before any person spends time, and a pass reveals nothing beyond "built and proved". Model screens only route, and a flag is itself a verdict. So flagged items reach the person mixed with unflagged ones, unmarked, and the person records a verdict on the unit before seeing any machine verdict, flag or issue list, then sees them and may revise, and both are kept. Where items cannot be mixed, the review is recorded as primed. This keeps one human reading independent, lets the machine add catches, and yields at no extra cost a measured rate at which the machine changed a human verdict. Flagging must be cheap, since a costlier "this is wrong" path brought more under-correction in one study [C; other: 2,784 US crowd workers; Beck2025, read in part in round one]. The time cost of judging blind first is unmeasured in mathematics; Tufano2024 found no time saved by reviewing machine-first.

**Confidence.** Low for mathematics (no study). Medium that a machine output shown first narrows attention and pulls verdicts (several controlled studies, other populations). Low that deciding first is the remedy: no study isolates it, Tufano2024 found no loss of catches from reviewing machine-first, and McAleese2024's teams added catches.

#### K19. Written policies on machine-written contributions: half treat them differently, never more leniently; five keep one standard with disclosure; one raises the bar for everyone; none rests on a measurement

**Found.** Twelve written policy texts were read. Counted by body or lineage they make eight: Mathlib (with pi-Base and Formal Conjectures), OEIS, Wikipedia (two guidelines), arXiv (two rules), the LMS, the Annals, Springer Nature and Elsevier. All are testimony [T; no people studied; written policies].

- **Different treatment by provenance: six texts, three lineages.**
  - *Mathlib's lineage.* pi-Base's AI policy says it is "adapted from mathlib's policy", and Formal Conjectures says "Follow the same AI usage conventions as Mathlib" [PiBase, FormalConjContrib, read in part this session]. Mathlib's own text was read in full at its 19 August 2026 version [MathlibAIPolicy]. It requires disclosure ("you must explain this in the PR description") and a label for substantial LLM-generated code. Its review team "will summarily close without comment any low quality PR produced using LLMs", and contributors must "understand all the content written by an AI". The bar is stated as one bar ("generality, integration with the remaining library and maintainability"), with the remark that code written by AI without a Lean expert's supervision "fails to meet that bar by a large margin". The kernel checks correctness for every author, so these rules concern quality and reviewer time. One of its reasons is the sentence pi-Base copies: "tools make different mistakes than humans". The policy changed about ten times between January and May 2026.
  - *OEIS, a higher correctness check for one kind of proof.* Every sequence must have a human author "responsible for the correctness of any content produced by a large language model". When an AI-assisted proof is added to an existing conjecture or empirical observation, "The proof itself should include a formal verification (i.e., with Lean or similar)". And "If any of your AI-assisted contributions are later found to be erroneous, then you risk having all your contributions reverted" [OEISAI, approved revision of 29 November 2026, read in full]. No such requirement for human proofs was found on two other OEIS pages read [I].
  - *Wikipedia, removal without review.* English Wikipedia prohibits LLM-generated article text. For editors with habitual AI use, edits "may be reverted without review", and keeping them requires someone to review them closely and assume responsibility [WikipediaNEWLLM, WikipediaLLMPRV, read in full].
- **One standard, with disclosure: five texts.** arXiv: authors "take full responsibility for all its contents, irrespective of how the contents were generated" [arXivAI, read in part]. The London Mathematical Society requires an "AI Declaration" covering "constructing or verifying proofs" [LMSAI, read in full]. The Annals of Mathematics asks authors to locate any AI-contributed proof in the paper and to take full responsibility for its correctness [AnnalsAI, read in part]. Springer Nature and Elsevier ask for disclosure [SpringerAI, ElsevierAI, read in part]. On the standard of correctness these agree with H8.
- **A rule for everyone, motivated by AI volume: one text.** arXiv computer science now requires every review article and position paper to pass outside review first, citing the volume LLMs produce [arXivCSReview, read in part]. It raises the bar for one kind of content whoever wrote it, which is an option clause P weighs.
- **A recommendation.** The Leiden Declaration asks organisations to hold "results obtained by automated techniques ... to standards that address the risks raised by those techniques", for example "insisting on formal verification when appropriate" [T; other: a 16-member working group; Leiden2026, read in full].
- **Testimony in the thread H cites** [T; mathematicians; Zulip2025, read in full this session; H: AI17]. Chow wrote first that a properly vetted argument's origin "doesn't matter, surely?". On 10 November he wrote "maybe a double standard isn't such a bad thing after all", for a strategic reason ("Maybe the loathing can be parlayed into support for ITPs"). Two days later Riehl wrote "deliberately a higher standard". Her higher standard was formal verification of machine-generated text: a different kind of check, not wider human review. Chow kept his objections: there is "not a clean separation" between human- and AI-generated proofs, and hard rules tied to disclosure invite misreporting.
- **No measurement.** No policy cites a study. No study was found that varied machine against human authorship of a proof and measured how closely reviewers checked it or how many errors they caught. The one detection study varied an authorship label on expository text and found no effect (FloresCruz2026, K17). Model-written mathematics has its own failures, but no human baseline was measured:
  - Of 200 machine candidate solutions to open Erdős problems that mathematicians graded definitively, 137 were "fundamentally flawed". 50 were "technically valid but mathematically vacuous": they solved the problem as literally stated rather than as Erdős intended, and the authors will revise those statements [O; other: one model's outputs graded by mathematicians; Feng2026, read in part].
  - Model re-proofs of Euclid cited foundational elements about 40% of the time, against 13% in human proofs [O; Li2026Style, abstract only].
  - Model judges share blind spots with model authors (K5: Kim2025, OPC2026).

**Bears on.** H8, P4, P3, H10; Q100, Q123, Q136, Q164.

**Against.**
- The follow-up's premise that "reading yields only one curated library's written policy (pi-Base)".
- H8's "who or what produced a proof does not matter", in part, as a description of practice in Mathlib's lineage, OEIS and Wikipedia [T]. The disclosure-only publishers keep one standard, as H8 does.

The *conclusion* forecast by the synthesis holds: whether provenance should set the admission standard cannot be settled by reading, and clause P is K's inference.

**Means for Archē.** See R2.4, clause P.

**Confidence.** Medium on what the policies say: twelve texts, read directly. Low on clause P: nothing measured bears on whether provenance should set the standard.

### R2.4 The ruling, revised

Each clause is marked **[E]** where evidence carries it, with the findings named, or **[I]** where it is K's own inference. "Error" means the share of passed items that are wrong, measured on similar material against a stated reference, or "unmeasured".

**General clauses.**

- **G1. Per claim, never per unit.** A unit carries one entry per claim: the claim, the check, the standard, the check's error, the date, and what was not checked. What a learner sees is computed from these entries.
  - [E, O: D5 and E4 (states differ per statement and per proof; hand-kept marks diverge from the formal side); Carreira2025 for a badge read as covering the whole (K17).]
  - [I: K8, the Means lines of AI24 and AI26, and the design.]
- **G2. Every claim has an explicit state, "not checked" included.**
  - [E, C on lay adults, abstract only: Pennycook2020, where adding verification tags to some true items removed the ambiguity about untagged ones (K17).]
  - [I: the transfer to a library display.]
- **G3. Each state's line says in plain words what was not checked.**
  - [E, weak: within one controlled study of lay adults, a sentence on what was not done moved credibility as much as a full explanation (Wingen2022, K17).]
  - [I: the wording.]
- **G4. One standard for checkers.** A person's reading is a check like any other and carries its error, or "error unmeasured".
  - [I.]
  - [E: no error rate of human review was found (K15), and single experts' fidelity accuracy was 78–84% (K16).]
- **G5. Any change lapses a claim.** A change to the prose, the formal statement, a helper or the pinned upstream sets the dependent fidelity and review claims back to "not checked since the change".
  - [E for practice: D5's textbook project marks a fidelity review stale when the prose, the Lean statement or a helper changes.]
  - [I: the extension to upstream changes and to human review (K4).]
- **G6. Order.**
  - Hard certificates (build, comparator, prover proof and disproof attempts, test lemmas) run before a person. A failure removes the item, and a pass reveals nothing beyond "built and proved". The comparator needs a reviewed statement file, so the statement's fidelity review comes first and the proof's machine check after it.
  - Model screens only route items, and a flag is itself a verdict. So flagged items reach the person mixed with a random share of unflagged ones, without saying which is which. The person records a verdict on the unit before seeing any machine verdict, flag or issue list for it, including a verdict-free issue list such as OPC's. Then the person may see them and revise, and both verdicts are kept. Where items cannot be mixed, the record says the review was primed by a flag.
  - [I: the order of checks, from cost; no study compares orders.]
  - [I: blind first, from anchoring shown in C studies outside mathematics (Berzak2016, Tufano2024's narrowed attention, Dratsch2023).]
  - [E against: no study isolates deciding first as a remedy (Bucinca2021); reviewing machine-first lost no catches in Tufano2024; machine-assisted teams added catches in McAleese2024 (K18).]
- **P. Provenance** [I; needs the owner ruling named in H8's settle_by].
  - Provenance (which person, model or pipeline wrote the unit, and from which source) is recorded on every unit. [E for practice: K14, and the disclosure rules in K19 (Mathlib's lineage, OEIS, arXiv, the LMS, the Annals, Springer Nature, Elsevier).]
  - The check that admits a claim as correct is the same whatever the author. For a formal claim it is the formal check. For a proof or other prose it is a named human reading: a model reading never admits it on its own, whoever wrote the unit, because an AI reading of a proof is a screen, not a certificate (K5). For the match of a sentence to a formal statement, whether a screen with a measured accept-side error may admit it, or only a person whose error is unmeasured, is left to the owner. Requiring a person there would sit uneasily with G4, since no figure shows people beating the best screens (K16). A writer's own reading never admits their own unit (H: AI25, its own inference for the same agent). [I]
  - Provenance may route reviewer attention. One example: machine solutions that answered a problem as literally stated rather than as intended (Feng2026, where the statements themselves were partly at fault). It does not lower or raise the bar. [I]
  - Shown to learners, provenance sits beside the checks, never alone. [E, C on lay adults, abstract only: Altay2024 (K17). I: the rule.]
  - The evidence on these points is testimony and a few controlled studies on other populations. What remains for the owner is whether material from human sources (H11's textbooks) may get a lighter check, which is reputation used as a prior (D: D16). OEIS (for one kind of proof, "should"), the Leiden Declaration and Riehl would instead ask a stronger check of machine-written work. Because Archē's units are machine-written by default (P3), either choice comes close to a rule for the whole library.

**Per claim.** In the evidence column, "May" refers to the second column and "Must" to the third.

| Claim (state) | May claim | Must say it did not check | Evidence |
|---|---|---|---|
| Not checked | Nothing. | "No check has been run on this claim." | May, Must: [I; E for showing it explicitly: Pennycook2020] |
| Formal statement stated | A Lean statement with this name type-checks at upstream commit C. | That it is provable; that it matches the sentence. | May: [E: E4 (blueprint states), K2]. Must: [I] |
| Formal statement proved, locally | This declaration's own proof checks. | That every lemma below it is proved; the match to the sentence; which proof. | May: [E: K2 (a build passes with `sorry` below)]. Must: [E: K2, E4] |
| Formal statement proved, over all ancestors | A comparator pass against a reviewed statement file: no `sorry` and only allowed axioms anywhere below, computed from the formal side, never from hand-set marks. An axiom listing alone is a quick check, not this state, since machine-written proofs have exploited checker bugs (K2). | The match to the sentence; which proof was given; that the taught proof is the one checked; that a learner could write it on paper. | May: [E: K2, E4; I for requiring the comparator]. Must: [E: K1, K3, D5, #12: F10] |
| Formal statement matches this sentence | Check X (a named person or a named machine screen) found no mismatch under house standard S on date D, with X's accept-side error, or "unmeasured". Which checks suffice to show the claim as matched is the owner's (below). | Every check not run; "no person has confirmed the match" if none has; whether S counts a true generalisation as a match. | May: [E: K1, K16, E18, E19 for the errors; I for the form]. Must: [E: D5 (the generalisation case); I] |
| Proved equivalent to reference R | A Lean proof that the formal statement is equivalent to R. | R's own match to the sentence, which is carried separately. Where two machine formalisations agree, their shared-error rate is unmeasured. | May: [I]. Must: [E: K1] |
| Judged equivalent to R by a BEq-style check | The check's heuristic found each statement derivable from the other. | Its false-accept rate (about 2% for BEq+ on ProofNetVerif), and that a vacuous derivation can pass ("it is trivial to prove one formalization assuming the other"). | May, Must: [E: Poiroux2025 (98.0–100% precision, 30.9–48.3% recall; one annotator)] |
| Proof formalised step by step | Archē's Lean proof follows the taught proof under a step map that a person reviewed. | Whether automation closed steps the taught proof spells out; whether a banned lemma was re-proved inline. | May: [E: K3 (Pistis), D5; I]. Must: [E: K3, #12: F10] |
| Read by a model | Model family M read the unit under standard S and named no error. | "This is a screen, not a proof check"; its miss rate on Archē's units, or "unmeasured". | May: [E: K5]. Must: [E: K5 for the miss rates; I, including AI25's own inference] |
| Reviewed by a human (unit) | Reader R, in area A, read the unit against standard S and background B, by the methods and over the parts recorded, and found no error. | The parts not read; omissions the writer did not type; "error of this review unmeasured" until measured. | May: [E: K15, D16, D18, B8, #12: F6; I for the form]. Must: [I, from K15] |
| Reviewed by sample (batch) | A sample of n units of batch Z was reviewed as above, with the errors found. | "This unit was not itself read." | May, Must: [I; no evidence bears on batch claims (H's Q100 row; K15)] |
| Prose (explanations, techniques, prerequisite lists) | "Not checked", "read by a model" or "reviewed by a human". | No check of any kind has a measured catch rate here. | May, Must: [E, as a search result: no catch rate was found (K8, AI25); I] |

Two further records are kept apart from these states. How a learner's answer was judged (rule, formal check, model or person) is recorded with the evidence (Q143). For a learner's prose translated into Lean, a green mark certifies only the machine's reading of the step; M3 shows that a mark alone let misreadings through [E: M3, #12: F11]. Showing in words what was proved is K's remedy, and M3 found it not sufficient on its own [I].

**What this leaves to the owner.**

- The provenance clause (P).
- Which checks suffice to admit "matches this sentence": a person, whose error is unmeasured, or a screen whose accept-side error is measured. This is the largest human line in R2.5.
- Whether a claim whose match to the sentence is unchecked may unlock a theorem (Q42).
- Whether a state whose error is unmeasured is shown at all.
- The house standard S: what may be omitted, and whether a true generalisation matches.
- The review budget (Q100).

### R2.5 Checks each state requires, for setting against the review budget (Q100)

No budget is estimated. Times are given only where a source reports them, as context.

| Claim (state) | Mechanical checks, no person | Measured checks, which give the state an error figure | Human checks per unit |
|---|---|---|---|
| Not checked | none | none | none |
| Formal statement stated | Build at the pin, re-run at each upgrade | none | none |
| Proved, locally / over all ancestors | Build; comparator against the reviewed statement file at each upgrade | none (no failure rate exists for the checks themselves, K2) | The reviewed statement file (its fidelity is the next row) |
| Matches this sentence | Prover proof and disproof attempts; test lemmas for new definitions; a model screen tuned for recall | A person re-reads a random sample of passed pairs, and planted mismatches are counted, per area. Readers judging blind against a reference give the accept-side error, of people as well as of machines. | A named reading of each pair the screen flags or leaves unresolved, mixed with a random share of unflagged pairs so that the reader cannot tell which were flagged. If the owner rules that only a person admits the match, every pair is read. Single experts took about 2.25 minutes a synthetic pair (FormalAlign2024). |
| Proved equivalent to R | Equivalence proof | The shared-error rate of agreeing pairs, from a sampled human reading | The reading of R, carried by R's own claim |
| Judged equivalent by a BEq-style check | The check | Its false-accept rate on Archē's pairs | none, beyond R's reading |
| Proof formalised step by step | Build; audit of the constants in the proof term for banned lemmas; dependency closure and independence flag (D5) | none | Review of the step map |
| Read by a model | The model run | Its miss rate on Archē's units, by expert re-grading of a sample or by planted errors, per area and kind | none |
| Reviewed by a human (unit) | A mechanical check of empty and degenerate cases (D18's own inference) | Planted-error trials (how many planted errors reviewers find); double reading of a sample with adjudication, which measures agreement, not shared misses | One reading per unit by a named reviewer in their area, against the written standard, with a coverage record and a verdict recorded before any machine verdict, flag or issue list is seen. As context: about 20–25 minutes per grading act of a university proof in QEDBench (K's arithmetic on a lower bound, K6); 8 to 10 hours a research paper (interviewees' estimate, Greiffenhagen2024). |
| Reviewed by sample (batch) | none | The batch's error estimate from the sample | The reading of the n sampled units, as above |
| Prose | none | Planted-error trials, if a catch rate is wanted | One reading per unit, as for "reviewed by a human" |
| All states, on change (G5) | Detect lapsed claims after any change and re-run the machine checks; a scheduled upstream bump lapses claims monthly or more often (K4) | none | Re-read the lapsed fidelity and review claims, perhaps only for units whose formal dependencies actually changed |
| All states, from learners | Log learners' "I think this step is wrong" reports and propagate flags along dependencies (D17's and AI27's own inferences) | Error rates found by review, split by provenance, so that clause P can be revisited | Triage of the reports; learners are not to be counted as an error-catching layer for draft content (AI27) |

### R2.6 What changed in the body

These places are marked "(revised in round two)":

- the summary;
- section 1.3 (tokens per word);
- K4 (the upgrade practice, now sourced);
- K5 ("best judge" corrected to the authors' primary judge);
- K6 (title, Inglis 2013, Berzak 2016, Koyama 2020);
- K8 (Found, Means and confidence);
- K9 (tokens per word, Erol 2025);
- K10 (Richardson 1968);
- K11 (Anthony 2005's participants);
- K14 (the provenance bullet);
- section 3 (superseded);
- section 4 rows Q42, Q99, Q100, Q101, Q126, Q137, Q143, Q148, Q158 and Q164;
- section 5 (follow-ups);
- section 6 rows H8, H10, H19 and P4;
- K1 (BEq+ described as a heuristic check; BeyondComp's stricter reading);
- section 1.1 and 1.2 (pointers and finding numbers);
- section 5 (Inglis 2013 now read);
- section 7.4 (K2 drew no objection);
- section 7.5 (round-two objections);
- section 8 (labels and new sources);
- section 9.

### R2.7 Where the evidence went against the working hypotheses

- **Review (holds, with corrections).** Inglis 2013 was read in full by #12 and by this session, not in part only by B. There are three judgement-task studies on contested proofs, not one, plus a pilot. D16's three data sets are independent and agree that refereeing varies. The interviews describe selective reading, while the self-reports are split.
- **Provenance (holds, with corrections).** The clause is K's inference and needs the owner ruling. "The only support is D16 and pi-Base" is wrong. Mathlib's lineage (pi-Base copies Mathlib's policy), OEIS and Wikipedia treat machine-written work differently, as do the Leiden Declaration and the Zulip testimony. All of this is testimony, and arXiv and four publishers keep one standard.
- **Labels (holds, with corrections).** d = 0.14–0.18 was measured with *no* information. One sentence of minimal information gave 0.21, as much as a full explanation within that study. Some sources are on students in mathematics courses (M3, Ayers 2021), though none on library state labels.
- **Fidelity (holds, with corrections).** Of E19's four sources of check errors, ReForm (ICLR 2026) and Poiroux (EMNLP 2025) are peer-reviewed; FormalMATH and BeyondComp are preprints. Two further sources used here are peer-reviewed: FormalAlign (ICLR 2025) and the audit Faults2026 (ICML 2026). FormalMATH spans olympiad to undergraduate statements. The figure to carry is the accept-side error, and no source reports it for a person's fidelity reading.
- **A grading note for the synthesis.** #12 grades the fidelity benchmarks (ReForm, BeyondComp, Herald, FormalMATH, FormalAlign, Poiroux) as controlled studies; E and K grade them as observation. Nothing in them is randomised, so K keeps O. Some of them do measure people: the Lean experts of FormalAlign and BeyondComp's reviewers.

### R2.8 Sources read for this round

Labels are this session's own readings. Section 8.6 lists the sources new to the report; labels upgraded for sources already listed are corrected in sections 8.1 to 8.5.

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

They reproduced the Lean documentation quotes; ProofNet's 118 of 371, BEq+'s 98.0 and 48.3, Herald's 101 of 151 and Wu's 38 of 150; the audit's 10,318, 4,833 and 398; the deprecation counts within 5% by a different pattern; the pinned Mathlib file and its `assert_not_exists Ultrafilter`; QEDBench's leniency and harshness figures and the base-rate arithmetic (about 2% and 1 in 6); Weber's 2–5–1 split and Greiffenhagen's counts; ProcessBench's and Pardos's figures; every cost figure in K9 from the stated assumptions and prices, and the prices against the provider's table; CostJudge's figures; the STACK and WeBWorK mechanisms and the Cardano identity (with x the left-hand side, x³ + 6x − 20 = 0, whose only real root is 2); the Stacks, π-Base and Mathlib list counts; that all 44 field-K questions have a row; and that the report contains no personal detail of the owner. K2 drew no objection (noted in round two).

### 7.5 Round two: objections to the follow-up, and answers

Three agents that did not write the round-two revision attacked it in parallel (workflow `wf_ba4807a6-de8`). Each was given the report, the other fields' reports and the source texts downloaded this session, and was told to check claims against the sources. One took human review (K15, K6, K8, the review rows of R2.4 and R2.5). One took the machine-checked claims and labels (K16, K17, the machine rows). One took order and provenance (K18, K19, clauses G6 and P), the housekeeping, the summary and the source tables. They raised 55 objections: 3 major, 23 moderate and 29 minor. Each was checked against the source text it quoted. All were accepted, one in part (pro-16).

| ID | Target | Objection (short) | Answer |
|---|---|---|---|
| rev-01 | K15, summary, Q100, 8.6 | Löwe's "such data does not exist" concerns the base rate of flawed submissions, not reviewers' miss rate; "exists" is stronger than "was found"; label too broad | Accepted. Now "no error rate ... was found [I]", Löwe cited for the base rate only; label narrowed. |
| rev-02 | K15, K6, Q100 | The survey item is conditional on accepting the main idea, the split is not significant, and its authors read it as support for selective refereeing; "most referees say they check every line" is wrong | Accepted. Rewritten as a split self-report with the condition, the significance and the authors' reading; K6 and Q100 changed to match. |
| rev-03 | K15 | Splitting the evidence into editors and referees does not follow the sources | Accepted. The split is now between interviews (selective in practice) and self-reports (split). |
| rev-04 | R2.7 | D16's three data sets share no author; the overlap is with other sources | Accepted. R2.7 and K15 say the data sets are independent, and name the overlap with Lowe2022 and Inglis2013. |
| rev-05 | K15, K6 | Greiffenhagen graded O in K15 and T in K6; survey self-reports graded inconsistently; population and "about 100" reports | Accepted. Interview accounts and self-reports are graded T, referee reports O; "more than 100"; publishers' staff named apart. |
| rev-06 | K15, 8.6 | Schroter was not read this session; the 2.58 of 9 figure garbled | Accepted. Labelled as known only from D's and H's accounts of the abstract; the figure restated. |
| rev-07 | K8 | K8 kept round one's "plausibility reading" headline and pointed to section 3 | Accepted. K8's Found and Means lines revised. |
| rev-08 | R2.5 | The 45 minutes and the 8–10 hours are not measurements of one review | Accepted. "Reported" replaces "measured"; 20–25 minutes per grading act, labelled K's arithmetic; 8–10 hours labelled an estimate. |
| rev-09 | Q137 | "Experts graded in their own areas" is QEDBench's; Inglis shows area changes the standard, not competence | Accepted. Row rewritten; the "only within declared areas" rule labelled inference. |
| rev-10 | K15 | Inglis and Alcock 2012 had no label or row | Accepted. Labelled known only from #12 and Inglis2013; row added in 8.6. |
| rev-11 | K15 | The Weber and Czocher account dropped the split on two proofs | Accepted. Added. |
| rev-12 | G5 | K4 shows no practice of upstream lapses | Accepted. Label split: practice for prose, statement and helper (D5); upstream and human review inference. |
| rev-13 | G1 | K8, AI24 and AI26 recommendations are inference, not evidence | Accepted. Label split into O evidence (D5, E4, Carreira) and inference. |
| rev-14 | R2.2 | B8's wording follows the authors' own gloss | Accepted. Noted. |
| rev-15 | K15 | Dreher and Heinze's Oberwolfach survey (D17) left out | Accepted. Added, known only from D's account. |
| rev-16 | Summary | Item 5's confidence differs from K15's | Accepted. "High that review varies; medium on the standard." |
| rev-17 | K6 | "Mixed" evidence on solving first: none points the other way | Accepted. Now "thin, and leans towards an independent first reading"; Koyama's finding restated. |
| mac-01 | K17, summary, G3 | "Saying what was not done carried the effect" compares two studies; study 2's interval includes 0.21; study 5 had no bare-label arm | Accepted (major). Narrowed to "moved credibility as much as a full explanation within one study"; whether it beats a bare label is untested; G3 marked weak evidence. |
| mac-02 | R2.1, summary, Q42, G2 | Pennycook's implied truth effect is conditional on warnings on other items | Accepted. Conditional stated everywhere; G2 rests on tagging every item removing the ambiguity. |
| mac-03 | R2.1, K16, R2.7 | FormalAlign gives accuracy on a balanced set, not the accept-side error the ruling asks for | Accepted. "78–84% accurate; accept-side error not reported"; human reading carries "unmeasured". |
| mac-04 | K16 | ReForm's precision row gives a conditional accept-side error | Accepted. 11–25% given, conditional on the unstated positive class. |
| mac-05 | K16, Q99 | BeyondComp's 4% is the most favourable reading; 26–30% if all reviewers must agree | Accepted. Range and caveats given in K16 and Q99. |
| mac-06 | K16, Q99 | Formal Conjectures' 100 are a sample of solved, test, API and textbook statements, not 100 research statements | Accepted. Corrected, with the review process's change over time. |
| mac-07 | R2.4, R2.5, K16 | "Equivalent to R" conflates a Lean equivalence proof with BEq's heuristic, which errs and has a vacuity loophole | Accepted. Row split into "proved equivalent" and "judged equivalent by a BEq-style check" with its false-accept rate. |
| mac-08 | R2.2, K16, K17, R2.7 | LeanSide's participants were mostly computer-science majors, not mathematics undergraduates | Accepted. Population corrected everywhere. |
| mac-09 | K17 | No controlled study shows over-reading of a positive mark; Gallegos2026 omitted | Accepted. Confidence split (low on over-reading, medium on absence with warnings); Gallegos added; the "claim about checking" reading labelled inference. |
| mac-10 | R2.4 | E/I tags not per clause; "admits no model-written unit" and the step-back remedy are inference | Accepted. Evidence column now tags "May" and "Must" separately; both items marked I. |
| mac-11 | 8.6, R2.7 | FormalAlign was published at ICLR 2025; the peer-review count mixed sources | Accepted. Venue added; R2.7 recounted. |
| mac-12 | 8.2 | Poiroux and Faults2026 labels not updated for parts read in round two | Accepted. Updated. |
| mac-13 | K16 | The FormL4 kappa is over 60 statements; no label; "no figure exists" too broad | Accepted. Corrected and labelled; now "no accept-side error of a fidelity check exists". |
| mac-14 | R2.7, K16 | Some benchmark sources do take people as subjects | Accepted. Grading note and population tags corrected. |
| mac-15 | R2.4, K16, summary | Four internal inconsistencies (G5 against the repaired-statement clause; "unless reviewed"; R2.3 reference; the summary's split list); prose and model readings | Accepted. All four fixed; the prose row allows "read by a model". |
| mac-16 | R2.4, R2.5 | The axiom listing offered as equal to comparator, against K2's own recommendation | Accepted. Comparator against a reviewed statement file is required; the axiom listing is a quick check only. |
| mac-17 | K17 | Ayers recruited undergraduates and postgraduates; post-docs not shown | Accepted. Corrected. |
| mac-18 | K17 | Study 1's equivalence bound was small to medium; the explanation also moved adherence to standards | Accepted. Corrected. |
| mac-19 | K16, R2.1 | E4 gives no count of diverging projects; the formal-side computation is K2's | Accepted. Corrected. |
| pro-1 | K19, summary, H8 row, R2.1 | Five of the eleven policies keep one standard with disclosure; "minority position" overstated | Accepted (major). K19 now groups six differentiating texts (three lineages), five one-standard texts and one rule for everyone; "minority position" dropped; H8 row and summary rewritten. |
| pro-2 | K19 | arXiv's computer-science rule applies to every review article, whoever wrote it | Accepted. Reclassified as a rule for everyone, motivated by AI volume. |
| pro-3 | Clause P | P said the admitting check ignores provenance yet barred model readings only for model-written units | Accepted (major). P now says a model reading never admits a unit on its own, whoever wrote it; the writer's own reading never admits their unit; the open question is a lighter check for human-sourced material. |
| pro-4 | K18, G6, R2.5 | Screens that route flagged items reveal a verdict, so "show no verdict" conflicts with routing | Accepted. Hard certificates filter; model screens route; the routing reason and any issue list come after the human's verdict. |
| pro-5 | G6, R2.1 | The C evidence shows anchoring, not that deciding first is the remedy; Tufano found no loss of catches | Accepted. G6's label lists evidence for and against; R2.1 and K18 say so. |
| pro-6 | G6, summary, K18 | What is withheld from the reviewer differs between places | Accepted. One wording: any machine verdict, flag reason or issue list, including a verdict-free list. |
| pro-7 | R2.5 | Re-reading lapsed review claims is a human cost, not mechanical | Accepted. Row split; the human column lists re-reading after a change. |
| pro-8 | R2.5 | Learner reports cited as findings; AI27's caution left out | Accepted. Cited as D17's and AI27's own inferences, with the caution. |
| pro-9 | K18 | Westbrook's denominator is mandated administrations; voluntary checks went with fewer errors | Accepted. Corrected and added. |
| pro-10 | K18 | "Blind judges" not in the source; Berzak's parser-agreement result omitted | Accepted. Wording corrected; the result added. |
| pro-11 | Clause P | Not all policies record provenance | Accepted. Label limited to the disclosure rules. |
| pro-12 | Clause P, K19 | Feng's vacuous solutions partly reflect faulty problem statements | Accepted. Restated with that caveat. |
| pro-13 | K19 | Chow's "double standard" post came before Riehl's, not after | Accepted. Order corrected. |
| pro-14 | Summary | OEIS's rule is narrower and reads "should" | Accepted. The summary no longer generalises it; K19 quotes it in full. |
| pro-15 | Summary, R2.1 | Confidence differs between K19 and the summary | Accepted. "Medium on the policies; low on the clause." |
| pro-16 | Summary | Over a page; item 12 lacks a means clause; a stray comma | Accepted in part. Item 12 given a means clause and the comma fixed. The summary was cut from about 790 words (after the first corrections; 727 in the attacked draft) to about 690. Fifteen findings, each with a meaning and a confidence, do not fit in 550 words without dropping the means clauses the merge check asked for. |
| pro-17 | 1.3, K9 | The provider says its current tokenizer uses up to 1.35 times the tokens of earlier ones | Accepted. Added; the assumed range flagged as possibly low for formula-heavy text. |
| pro-18 | 8.4, 8.6 | Duplicate rows; DownstreamREADME misplaced; rows not used for a claim | Accepted. Duplicates removed, DownstreamREADME moved to 8.2, unused rows marked. |
| pro-19 | K19 | "Eleven policies in eight lineages" not reproducible | Accepted. Twelve texts, eight bodies or lineages, with the counting stated. |

**What the attackers tried and could not break.** Inglis 2013's figures and the Gazette instruction. Geist's and the survey's counts. Greiffenhagen's quotations. The OPC agreement. The FormalMATH, ReForm, Poiroux, BeyondComp and FormalAlign figures as printed. The Wingen effect sizes. Carreira's 3 of 10. The Pennycook and Altay quotations. The Tufano, Dratsch, Koyama, Parasuraman, McAleese and Beck figures. Every Mathlib, pi-Base, OEIS, LMS, Annals, Wikipedia and Leiden quotation. Feng's and Li's counts. The QEDBench harshness ranges and the "primary judge" correction. Erol's halving times and their annualisation. The OpenAI token ratio. The Richardson conditions. Anthony 2005's participants. The downstream service's description. That R2.5 lists checks per state without estimating a budget. That no personal detail of the owner appears.

### 7.6 Round two: check that the corrections appear

A further agent checked every answer in 7.5 against the body. It found 49 of the 55 corrections fully in place. It raised the points below, and all of them were accepted and corrected:
- K6 now separates interview accounts (T) from referee reports (O) (rev-05).
- QEDBench is cited for the matching of experts to their domains (rev-09).
- K15's confidence now counts four data sets (rev-15).
- Routed items are now mixed with unflagged ones, unmarked, or the review is recorded as primed, with one wording for what the reviewer may not see first (pro-4, pro-6).
- The 7.5 word count was corrected (pro-16).

It also found two contradictions that the corrections themselves had introduced, both fixed:
- "Tagging every item" overstated Pennycook, whose verification tags were on some items.
- The "matches this sentence" row conflicted with clause P. In a final review the row was restored to its per-check form (a named person or a named screen, each with its error), and clause P now leaves to the owner which checks suffice for that claim. This last change, and the mixing of flagged with unflagged items in G6, came after the attack and the correction check, and were not attacked.

Old wording also survived in other places, now revised:
- K1 (BEq+ as a proof; BeyondComp's favourable reading only);
- K6's Berzak sentence;
- the Q101 row and two evidence tags in R2.4 that cited inference as evidence;
- K19's title;
- "five publishers" (arXiv is a preprint server);
- K17's count of computer-science majors;
- section 9's limits line;
- section 5's list of unread sources;
- sections 1.1 and 1.2;
- R2.6's list.

## 8. Sources and how they were read

Each source is labelled by the best reading made in this session. "Flag" marks a source that matters and was not read in full or in part; the owner may wish to fetch it.

### 8.1 Entry of mathematics on a screen

| Key | Source | How read | Flag |
|---|---|---|---|
| Anthony2005 | Anthony, Yang, Koedinger (2005). Evaluation of multimodal input for entering mathematical equations on the computer. CHI 2005 Extended Abstracts. <https://www.cs.cmu.edu/~lanthony/papers/anthony-et-al-CHI2005.pdf> | read in full (round one); participants re-checked in round two: 48 "graduate or undergraduate students" | |
| Anthony2007 | Anthony, Yang, Koedinger (2007). Benefits of handwritten input for students learning algebra equation solving. AIEd 2007. <https://www.cs.cmu.edu/~lanthony/papers/anthony-et-al-AIEd2007.pdf> | read in full (second reader) | |
| AnthonyProject | Anthony. Multimodal algebra equation solving, project page, CMU. <https://www.cs.cmu.edu/~lanthony/research/multimodal/index.html> | read in full | |
| Seitz2025 | Seitz, Lengfeld, Timofte (2025). The return of structural handwritten mathematical expression recognition. arXiv:2508.19773. | read in part (evaluation, Tables 1–2, limitations) | |
| CROHME2023 | Xie et al. (2023). ICDAR 2023 CROHME competition report. | known only from Seitz2025's account | flag |
| STACKdocs | STACK documentation, Answer tests: Equivalence. <https://docs.stack-assessment.org/en/Authoring/Answer_Tests/Equivalence/> | read in part (equivalence page) | |
| WeBWorKsource | openwebwork/pg, lib/Value/Formula.pm and lib/Value.pm. <https://github.com/openwebwork/pg> | read in part (comparison, test points, default flags) | |
| Richardson1968 | Richardson (1968). Some undecidable problems involving elementary functions of a real variable. Journal of Symbolic Logic 33(4), 514–520. | not read: the publisher's page gives only an extract; the theorem is known from secondary accounts (Wikipedia, read in full; the CRC Concise Encyclopedia of Mathematics, read in part), read in round two | flag |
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
| Faults2026 | Ammanamanchi, Bhat, Biderman (2026). Faults in our formal benchmarking. ICML 2026, arXiv:2606.29493. | read in part (sections 1–5, appendices G.6, H; in round two also appendix B.1.3, Tables 6 and 13) | |
| Wu2022 | Wu et al. (2022). Autoformalization with large language models. NeurIPS 2022, arXiv:2205.12615. | read in part (4.4, 6.2) | |
| BeyondComp2026 | Zhang et al. (2026). Beyond compilation: evaluating faithful natural-language-to-Lean statement formalization. arXiv:2606.31002v4. | read in part (sections 2–5, tables, appendix J.5) | |
| Poiroux2025 | Poiroux, Weiss, Kuncak, Bosselut (2025). Reliable evaluation and benchmarks for statement autoformalization. EMNLP 2025, arXiv:2406.07222. | read in part (section 3, 4.2, appendix A.2; in round two also Limitations and appendices A.4–A.6, Table 7) | |
| Herald2025 | Gao et al. (2025). Herald: a natural language annotated Lean 4 dataset. ICLR 2025, arXiv:2410.10878. | read in part (pipeline, appendix D) | |
| Pistis2026 | Mao et al. (2026). Does the proof prove it that way? Faithful formalization of Elements proofs. arXiv:2608.15432. | read in part (evaluation, Table 2, related work, limitations, appendix A.3) | |
| Fonseca2017 | Fonseca, Zhang, Wang, Krishnamurthy (2017). An empirical study on the correctness of formally verified distributed systems. EuroSys 2017. | read in part (abstract, section 1, Figure 3) | |
| GrowingMathlib2025 | Baanen et al. (2025). Growing Mathlib: maintenance of a large scale mathematical library. CICM 2025, arXiv:2508.21593. | read in part (sections 1, 3, 5, 6, 8) | |
| DownstreamDashboard | Mathlib downstream report, snapshot of 30 November 2026. <https://leanprover-community.github.io/downstream-reports/> | read in full (one snapshot) | |
| DownstreamREADME | Mathlib downstream reports, README of the service (twice-daily builds, bisection with hopscotch, scheduled pin bumps). | read in part (round two) | |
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
| Inglis2013 | Inglis, Mejia-Ramos, Weber, Alcock (2013). On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2). Author manuscript <https://sites.math.rutgers.edu/~jpmejia/files/Inglis%20Mejia%20Weber%20Alcock.pdf> | read in full in round two (author manuscript, sections 1–6, footnotes, Tables 1–2); round one had a search snippet only. Field #12 also read it in full, field B in part | |
| Beck2025 | Beck, Eckman, Kern, Kreuter (2025). Bias in the loop: how humans evaluate AI-generated suggestions. arXiv:2509.08514. | read in part (abstract, section 4 design, 5.1 results, limitations) | |
| Berzak2016 | Berzak et al. (2016). Anchoring and agreement in syntactic annotations. EMNLP 2016. <https://aclanthology.org/D16-1239.pdf> | read in part in round two (abstract, sections 1–4, discussion); abstract only in round one | flagged by the merge check; now read |
| Koyama2020 | Koyama et al. (2020). Effectiveness of double checking to reduce medication administration errors. BMJ Quality & Safety 29(7). | read in part in round two (open-access text via Europe PMC); abstract only in round one | flagged by the merge check; now read |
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
| Erol2025 | Erol et al. (2025). Cost-of-pass: an economic framework for evaluating language models. ICLR 2026, arXiv 2504.13359v2. | read in part in round two (abstract, 3.3); known only from PriceProgress2026's account in round one | flagged by the merge check; now read |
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

### 8.6 Sources added in round two

| Key | Source | How read | Flag |
|---|---|---|---|
| MejiaRamosWeber2014 | Mejía-Ramos, Weber (2014). Why and how mathematicians read proofs: further evidence from a survey study. Educational Studies in Mathematics 85(2). Author manuscript <http://www.math.rutgers.edu/~jpmejia/files/Mejia-Ramos%20&%20Weber%20(survey).pdf> | read in full (except references) | |
| Geist2010 | Geist, Löwe, Van Kerkhove (2010). Peer review and knowledge by testimony in mathematics. In *PhiMSAMP*, College Publications. <http://www.lib.uni-bonn.de/PhiMSAMP/Data/Book/PhiMSAMP-bk_GeistLoeweVanKerkhove.pdf> | read in part (section 5, 6.3, opening of 7) | |
| Lowe2022 | Löwe (2022). Measuring the agreement of mathematical peer reviewers. Axiomathes 32 (Suppl 3). <https://doi.org/10.1007/s10516-022-09647-x> | read in part (abstract, start of 1.1, start of 3, end of 4.1, start of 4.2) | |
| FransKosolosky2014 | Frans, Kosolosky (2014). Mathematical proofs in practice: revisiting the reliability of published mathematical proofs. Theoria 81. <https://ojs.ehu.eus/index.php/THEORIA/article/download/10758/11768> | read in part (4.1, 4.2, conclusion) | |
| Schroter2008 | Schroter et al. (2008). What errors do peer reviewers detect, and does training improve their ability to detect them? J R Soc Med 101(10). | known only from D's and H's accounts, both of the abstract (two downloads failed this session) | flag |
| InglisAlcock2012 | Inglis, Alcock (2012). Expert and novice approaches to reading mathematical proofs. Journal for Research in Mathematics Education 43(4). | known only from #12's F6 and Inglis2013's account | |
| DreherHeinze2018 | Dreher, Heinze (2018). Mathematicians' criteria for accepting theorems and proofs: an international study. Proceedings of PME 42, vol. 2. | known only from D's account (D17) | |
| WeberCzocher2019 | Weber, Czocher (2019). On mathematicians' disagreements on what constitutes a proof. Research in Mathematics Education 21(3). | search snippet only; detail known only from #12's account | flag |
| ReForm2025 | ReForm: reflective autoformalization. ICLR 2026. arXiv 2510.24592. | read in part (4.5, Table 3, appendix B) | |
| FormalMATH2025 | Yu et al. (2025). FormalMATH: benchmarking formal mathematical reasoning of large language models. Preprint, arXiv 2505.02735. | read in part (pipeline, Table 2) | |
| FormalAlign2024 | Lu et al. FormalAlign. ICLR 2025; arXiv 2410.10135 (field H's Lu2024). | read in part (arXiv version 1: appendix G, Table 11; appendix G not checked against the published version) | |
| FormalConj2026 | Firsching, Lezeau, Mercuri, Horváth et al. (2026). Formal Conjectures. arXiv 2605.13171v2 (NeurIPS 2026 Datasets and Benchmarks, per an author comment). | read in part (3.4, 4.2, Table 5) | |
| LeanSide2026 | Guo et al. (2026). LeanSide: a formally verified co-reasoning system for natural-language proofs. arXiv 2610.00760. | search snippet only (grep of a download); detail known from #12's F11 and M's M3 | |
| FormL4 | Lu et al. (2024). Process-driven autoformalization in Lean 4. arXiv 2406.01940. | search snippet only (grep of a download); detail known from M's M2 | |
| Wingen2022 | Wingen, Berkessel, Dohle (2022). Caution, preprint! Brief explanations allow nonscientists to differentiate between preprints and peer-reviewed journal articles. Advances in Methods and Practices in Psychological Science 5(1). <https://madoc.bib.uni-mannheim.de/64907/> | read in part (abstract, studies 1–5, general discussion) | |
| Carreira2025 | Carreira, Ferreira, Mendes, Christin (2025). Are users more willing to use formally verified password managers? Preprint, arXiv 2504.02124v2. | read in part (abstract, 4, 5.1, 6) | |
| Pennycook2020 | Pennycook, Bear, Collins, Rand (2020). The implied truth effect. Management Science 66(11). | abstract only (full text refused three times) | flag |
| Gallegos2026 | Gallegos et al. (2026). Labeling messages as AI-generated does not reduce their persuasive effects. PNAS Nexus. | known only from H's account (AI26, abstract only) | |
| Altay2024 | Altay, Gilardi (2024). People are skeptical of headlines labeled as AI-generated, even if true or human-made, because they assume full AI automation. PNAS Nexus 3(10). | abstract only this session (read in part by H) | |
| Ayers2021 | Ayers (2021). A tool for producing verified, explainable proofs. PhD thesis, University of Cambridge. <https://www.edayers.com/ayers_thesis_final.pdf> | read in part (chapter 6) | |
| FloresCruz2026 | Flores Cruz (2026). Detecting error in AI-generated text: the effects of authorship and word presentation speed. PhD dissertation, University of Central Florida. | abstract only | flag |
| Tufano2024 | Tufano et al. (2024). Deep learning-based code reviews: a paradigm shift or a double-edged sword? Preprint, arXiv 2411.11401v3. | read in part (abstract, introduction, III.B, IV) | |
| Bucinca2021 | Buçinca, Malaya, Gajos (2021). To trust or to think: cognitive forcing functions can reduce overreliance on AI. CSCW. arXiv 2102.09692. | read in part (abstract, 3.2, 4.1) | |
| Dratsch2023 | Dratsch et al. (2023). Automation bias in mammography: the impact of artificial intelligence BI-RADS suggestions on reader performance. Radiology 307(4). | abstract only | |
| Parasuraman2010 | Parasuraman, Manzey (2010). Complacency and bias in human use of automation. Human Factors 52(3). | abstract only | |
| Westbrook2021 | Westbrook et al. (2021). Double-checking of medication administration in a paediatric hospital (PubMed 32769177). BMJ Quality & Safety 30(4). | abstract only | |
| McAleese2024 | McAleese et al. (2024). LLM critics help catch LLM bugs. arXiv 2407.00215. | read in part (abstract, 1, team results) | |
| MathlibAIPolicy | leanprover-community, "Contributing to mathlib", section "Use of AI" (source at commit dd3758e0, 19 August 2026), and its git history. | read in full (history read in part) | |
| PiBase (AI policy) | pi-base/data, CONTRIBUTING.md, "AI Policy" (in the repository since 1 August 2026). | read in part (that section in full) | |
| FormalConjContrib | google-deepmind/formal-conjectures, CONTRIBUTING.md. | read in part (AI passages) | |
| OEISAI | OEIS wiki, "Use of AI for OEIS Submissions", approved revision of 29 November 2026. | read in full | |
| arXivAI | arXiv moderation, "Policy for authors' use of generative AI language tools". | read in part (that section in full) | |
| arXivCSReview | arXiv blog, 31 October 2025, review articles and position papers in computer science. | read in part | |
| arXivOneStrike | arXiv's one-strike rule on hallucinated AI content (2026). | known only from a CERN Courier article (read in full); not used for a claim in the final text | |
| WikipediaNEWLLM, WikipediaLLMPRV | English Wikipedia guideline on writing articles with LLMs; guideline on presumptive removal of AI-generated content. | read in full (raw wikitext) | |
| LMSAI | London Mathematical Society, Ethical policy for journals, AI (October 2026). | read in full | |
| AnnalsAI | Annals of Mathematics, submission guidelines, "AI & LLM Policy". | read in part (that section) | |
| SpringerAI, ElsevierAI | Springer Nature editorial policy on AI; Elsevier generative AI policies for journals. | read in part | |
| AMSAI | AMS, Use of Artificial Intelligence (journals policy). | search snippet only (page refused, HTTP 403); not used for a claim in the final text | flag |
| Leiden2026 | Leiden Declaration on AI and Mathematics (2026). arXiv 2609.35334v2. | read in full | |
| ZulipPNTDisclosure | Lean Zulip, PrimeNumberTheorem+ stream, "Disclosure of AI tools in PRs", January 2026. | read in full; not used for a claim in the final text | |
| Zulip2025 | Lean Zulip, "Discussion: AI-written mathematical proofs", November–December 2025. | read in full | |
| Feng2026 | Feng, Trinh et al. (2026). Semi-autonomous mathematics discovery with Gemini: a case study on the Erdős problems. arXiv 2601.22401v3. | read in part (abstract, section 1) | |
| Li2026Style | Li et al. (2026). AI has its own style in mathematical proving. arXiv 2611.16527v1. | abstract only | |
| OpenAITokens | OpenAI Help Center, "Understanding and counting tokens". | read in full | |
| AnthropicRefTokenizer | The provider's model reference bundled with this session's tools (cached 3 November 2026), tokenizer notes. | read in part | |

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

**Limits.** Everything rests on documents, systems and benchmarks; no learner, mathematician or reviewer was consulted, and no Lean was compiled. Model-dependent rates will drift. The reports of fields D and H and of design question #12 were not merged at revision 4195e3f. They have since merged and are reconciled in the round-two section (revised in round two).

### Round two (follow-up 1 of the first synthesis; revised in round two)

**Phases and agents.**

| Phase | What it did | Agents | Subagent tokens | Running time |
|---|---|---|---|---|
| Plan | The main session read the brief, the vision statement, this report, the synthesis (H8, H10, P4, follow-up 1, owner rulings), ticket #24's merge-check notes and the cited findings of D, H, #12, E, M, F, J and B. | 0 | — | — |
| Read (`wf_4e687c04-2b7`) | Five readers in parallel: human review; labels, order and provenance in H, J and M; fidelity in E, M, #12 and D; written AI policies (search); housekeeping. At most three were allowed to search. | 5 | about 1.14 million | about 27 minutes |
| Draft | The main session wrote K15–K19, R2.4, R2.5, the body revisions and the summary. | 0 | — | — |
| Attack (`wf_ba4807a6-de8`) | Three attackers in parallel, given the report and the source texts; 55 objections (7.5). | 3 | about 0.73 million | about 16 minutes |
| Corrections | The main session checked each objection against its quoted source and corrected the body. | 0 | — | — |
| Correction check | One agent checked that every correction marked in 7.5 appears in the body; 6 partial and 16 further points were fixed (7.6). | 1 | about 0.20 million | about 5 minutes |

**Cost record.** 9 agent runs, at most 5 at once (the readers; at most 3 of them search-heavy). About 2.07 million subagent tokens. About 1.2 hours from the session's start (04:03 UTC on 1 December 2026) to the final commit.

**Models.** The main session and every workflow agent ran on the model the owner chose for research sessions. The session's record shows that model serving every turn, with no fallback. Model identifiers are kept out of committed files by a rule of this session's environment. The adviser configured for the branch was consulted before drafting and before finishing.

**Refused or failed.** Searches: the readers used 17 and the attackers 1; none was refused. Downloads were refused or failed for:
- Schroter2008 (twice);
- Pennycook2020, Altay2024 and Parasuraman2010 (publisher pages returned HTML);
- Koyama2020 at two hosts (it was read through Europe PMC's XML instead);
- the AMS AI policy (HTTP 403);
- the full texts of Weber and Czocher 2019 and Richardson 1968 (not found).

GitHub's API was refused for three outside repositories' histories, and blobless clones were used instead, with no code run. A Claude tokenizer could not be measured, because the session holds no API key. No agent failed.

**Limits.** As in round one: documents, systems and benchmarks only; no learner, mathematician or reviewer was consulted. Every label study is on lay adults, password-manager users or small groups of students, and no source studied a library's state display or the fixed audience.
