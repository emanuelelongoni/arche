# Field M report

Turning formalised proofs back into explanations for people, and what formal libraries can and cannot give a learner.

## Summary for the owner

**What was done.** Eight agents read about 70 sources and counted comments in the pinned Mathlib. Six others attacked every finding; section 7 answers their 121 objections, mostly by correction, and a last agent checked the corrections. No source concerns the fixed audience.

**Findings, what each means, and confidence.**

1. **Prose generated from a formal proof is new prose with its own errors** (M1; P4, Q102). Every fidelity judgement found was small and run by a study with a stake in it; in published examples we found unflagged errors. *Means:* "machine-checked" never passes to generated text. *Confidence:* medium on direction, low on any rate.
2. **Generating the sentence from the formal statement does not close the gap that blocks the design** (M2; Q99). Four Lean experts called 0.575 of model renderings of a filtered random sample of Mathlib statements a "success" (probably optimistic), against 0.875 for basic ones, and agreed only fairly. *Means:* option (c) of Q99 still needs a separate check. *Confidence:* low to medium.
3. **Under a green check, students missed some misreadings even with the proved claim shown back** (M3; P4, H20); confidence grew from checking each step, not from the mark. *Means:* showing back is necessary, not sufficient. *Confidence:* low; 23 students.
4. **Mathlib rarely states a proof's idea** (M4; P5, H6): about 1–3% of files do, though over half of proofs of 40 lines or more carry a comment. Readers value the sketch and the hard step, which formal proofs omit, and cited reasons, which they supply. *Means:* ideas and motivation must be written; the library gives statements, checks and some raw text. *Confidence:* high on counts, medium otherwise.
5. **Library proofs are shaped for a large reusable library** (M5; P8): tactic proofs of two steps at the median, general lemmas, automation, sometimes another route. *Means:* where the route differs from the taught proof, Archē formalises the taught one. *Confidence:* high on shape; medium on route and automation.
6. **No step size suits every reader** (M6; H22, Q13). Students' own steps were mostly one to three uses of a named lemma; tutors disagreed even on single steps. *Means:* grain follows the profile. *Confidence:* medium on tutors, none on readers.
7. **One short positive test of displays built on a formal proof** (M7; H19, Q158): computed worked examples beat a written proof plus a chatbot for 16 computer-science students, tested at once, but not on ordering the steps. *Means:* a candidate aid, not a default; on-demand commentary once harmed retention (B2). *Confidence:* low.
8. **No technique label read off formal proofs has been validated** (M8; H3, H20, Q25). *Means:* techniques are tagged at authoring. *Confidence:* medium on the absence.
9. **Raw machine-found proofs are hard to read, as library proofs often are** (M9; H8); making them readable is human and tool work, unrated by readers. *Means:* raw output is rewritten and reviewed before learners see it. *Confidence:* low to medium.
10. **No source read measured learning beyond an hour, or this audience** (M10; two unopened studies may be exceptions). *Means:* prototypes with delayed tests decide. *Confidence:* medium.

**On the hypotheses.** None is refuted as written. Sharpened: P4 ("machine-checked" belongs to the formal object, at most to reviewed prose aligned step by step with it); H8 (raw formal output is not teaching text, whoever produced it; provenance matters little once rewritten and reviewed; extra checking of machine proofs is disputed, AI17); H6 (formal proofs show the packaging, not the idea). H20's technique recognition gets no support from formal checking.

**What stays unknown.** Learning from formal-derived explanations beyond an hour; what long-term adult learners take from them; an independent fidelity rate for current models on library statements and proofs.

**Ideas not considered before.**
- Confirming the shown-back claim at each step, before any green mark (considered and set aside as tedious by LeanSide's authors).
- Worked examples and dependency links computed from a formal proof, as a lesson aid.
- Grain counted as uses of named lemmas, on Archē's own step-aligned proofs.
- Mathlib's long commented proofs as raw text for authors.

## Contents

1. What this report is, and how to read it
2. Findings M1 to M10
3. The case study's questions
4. What the evidence says about each hypothesis
5. What was left out, and follow-ups
6. Sources and how each was read
7. Objections and answers
8. How the report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field M asks what is known about turning formal proofs, and formal libraries generally, into explanations a person can learn from, and what formal libraries can and cannot give a learner.

Terms used throughout:
- A *formal proof* is a proof written in the language of a proof assistant (such as Lean, Isabelle, Coq or Nuprl) and checked by it. *Mathlib* is Lean's main library.
- *Informalisation* is the reverse of formalisation: producing ordinary mathematical prose from a formal statement or proof.
- A *tactic* is a command in a formal proof that tells the proof assistant how to make progress (for example `rw`, rewrite with an equation, or `simp`, simplify automatically with a stock of lemmas). A proof in *term mode* is written as a single expression instead of a sequence of tactics.
- A *docstring* is a comment attached to a declaration that documentation tools display; a *module note* is the comment at the head of a file.
- *Kappa* (Cohen's or Fleiss') measures agreement between raters beyond chance: 0 is chance, 1 perfect; about 0.2 to 0.4 is usually called fair and 0.4 to 0.6 moderate.
- An *ultrafilter* is a device of general topology; one standard proof that a product of compact spaces is compact uses ultrafilters instead of open covers.

Other reports of this wave already hold much that touches this field, and this report cites them rather than surveying again: the fidelity of formal statements and the checks of it (field E, E18 and E19; field K, K1), blueprints and the one step-aligned formalisation found (E4, K3), Mathlib keeping one proof per result (E1), the classroom comparisons with Lean (E20), proof layout and commentary (field B, B1 and B2), and the reliability of AI explanations and labels (field H, AI16, AI17 and AI26). The handover from field E named two things for this field: generated prose and step alignment. They are M1, M2 and section 3's Q102.

A finding is kept only if it could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted. Systems with no evaluation are mentioned only where they show what has and has not been tried.

### 1.2 Labels

H1 to H27 are the hypotheses of the vision statement. P1 to P9 are its nine unruled proposals, numbered as in the first case study (its section 1.2): P1 no points or streaks; P2 the profile drawn from ordinary work; P3 AI spent when a unit is made; P4 three visible content states; P5 a unit is one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours choose routes; P8 alternative formalised proofs live in Archē's own Lean project; P9 gaps on learners' routes set the build order. Q01 to Q165 are the case study's questions; ten are routed to field M. M1 to M10 are this report's findings. E, K, B, H and D numbers refer to the merged reports of those fields.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence (controlled study, observation, expert testimony, our own inference), who was studied, the hypotheses, and the sources. Where no person was studied (a library, a program's output), the label says so. Populations are named exactly. No source studied the fixed audience: adults who study proof-based mathematics for years for its own sake. "Our own inference" marks what this report concludes and no source states. "Our count" marks figures this session computed from the pinned Mathlib (section 8.3).

### 1.4 How sources were read

Every source marked "read in full" or "read in part" was downloaded and its text extracted, then read by an agent of this session. Other labels: abstract only; search snippet only; known only from another source's account; recalled, not opened. No label was upgraded. Where the sweep read a source whole and the deep read re-checked only passages, the table in section 6 says both. One agent used a fetch tool that summarises pages, to locate quotes only; each quote used was then checked against the downloaded page.

## 2. Findings

### A. Making explanations from formal proofs and statements

#### M1. Prose generated from a formal proof is new prose with its own errors; every fidelity judgement found was small and run by a study with a stake in the result, and close reading found errors

**Found.** Programs that write prose from formal or machine proofs go back to the 1990s (PROVERB and P.rex at Saarbrücken; Coscoy, Kahn and Théry for Coq; Holland-Minkley, Barzilay and Constable for Nuprl). Of those opened, three had their output judged for fidelity, all on small samples (one rater, or 10 to 20 items) and in studies with a stake in the result:

- **Nuprl, 1999 and 2002.** The 1999 authors ran their generator on 37 proofs and "obtained an accurate and readable version of the proof in each case"; no method or outside judge is given. In 2002 one "Nuprl-familiar expert in formal logic" judged 20 held-out proofs, different from the 1999 ones, on whether texts "preserved the main ideas of the formal proofs without introducing ambiguities": 17 of 20 texts from the 1999 system passed, against 20 of 20 from a version with a learned word chooser. The 2002 judges were "graduate students and researchers in computer science", not the authors; but blinding of the fidelity expert is not stated, the three failures are not described, and the first author of the 2002 paper co-wrote the 1999 system that served as the baseline `[our reading]`.
- **Lean, 2025 (Hattori and others).** A pipeline turns each tactic step of a Lean proof into prose with hand-made templates per tactic and a library of lemma descriptions, then summarises recursively along the proof's structure. "The first authors, who holds a degree in applied mathematics" rated 1,242 steps from 38 formal proofs (17 textbook proofs written by hand "according to the structure of the original proofs", and 21 lemmas): with templates and the lemma library, 89.05% "Correct" and 5.15% "Misinformation"; with templates alone, 83.09% and 8.05%; without templates about 54% correct, the loss being incomplete or redundant text rather than more errors (Misinformation 2.5–3.5%). When all steps were summarised in one pass instead of recursively, "four [of 17] included reasoning not in the original proof and/or contained substantial logical inconsistencies"; the recursive summaries did not, which the authors put down to input size. Building a template "for every possible operation executable by a tactic" is "extremely time-consuming". For Mathlib and its Archive the paper gives four worked examples and no rate. Reading two of them, we found errors the authors do not flag: one states for "a metric space" a result whose proof needs a real (semi)normed space (false under the discrete metric), and drops the hypothesis r ≠ 0, which matters only in a trivial space; another names two of three triangle sides wrongly `[our own inference]`. Textbook-shaped formal proofs are the easy case for faithful rendering `[our own inference]`.
- **FormL4, 2024.** In a model-selection check, four annotators judged on 10 Mathlib theorems whether each model's informalised statement and proof were "semantically equivalent" to the Lean ones: 70% to 80% by model, with the paper's two appendices giving different figures for the same check. The paper also says "it is usually infeasible to perfectly translate a set of formal proofs to a natural language ... formal proofs are often expressed in pre-defined lemmas or environments that are exclusively constructed in the Lean 4 language", and does not aim at "strict semantic alignment".

Two large corpora pair Lean proofs with generated prose and carry no measured fidelity. Herald (2024–2025; 44,000 to 45,000 proof pairs, "one of the largest" by its own account) translates each tactic line and then summarises; its proof pairs were assessed only through four worked examples. Its authors write that "the level of detail in the translated proofs is closer to formal language rather than natural language", and that their rule against formal words in formulas "is often violated". In one example they praise, the summary calls a sufficient condition "equivalent"; the stepwise text had it right `[our own inference]`. TheoremLlama's corpus of 106,852 Mathlib theorems with generated proofs is larger.

Errors appeared at each stage we could see: the rendering of single steps (about 5% of steps), the rendering of the statement (the "metric space" slip), and summaries made in one pass `[our own inference, from few cases]`.

**Bears on.** P4, H10, P3; Q102 option (c), Q101, Q99.

**Means for Archē.** Text generated from a checked formal proof is not checked. "Machine-checked" applies to the formal object only; generated text needs its own review. The makers' unqualified verdicts ("accurate and readable") were never tested by an independent judge. Step-by-step rendering of tactics needs per-tactic templates and still reads like formal language; summaries read better and can shift meaning. Generating proof prose at authoring time (P3) is possible, at the cost of reviewing each text `[our own inference]`.

**Confidence.** Medium that generated proof prose contains errors its makers do not report (three small judged checks and our reading of three published examples). Low on any rate: one rater, 38 hand-written formal proofs, one textbook.

`[observation (outputs rated by their authors, by one formal-logic expert, or by four annotators on 10 items; our own reading of published examples); other: program outputs, no learners; bears on P4, H10, P3, Q102; sources HollandMinkley1999, BarzilayLee2002, Hattori2025, FormL4, Herald2025, TheoremLlama2024]`

#### M2. Generating the sentence from the formal statement does not close the gap that blocks the design: on a filtered random sample of Mathlib statements, raters called 0.575 of renderings a success, and they agreed only fairly

**Found.** Option (c) of the blocking question Q99 is to generate the sentence a learner reads from the formal statement.

- In FormL4 (2024; the model was Gemini-Pro-1.5), four "human experts in Lean 4" rated 60 model renderings of Mathlib statements. The check is of "informalization success specific to statement translation", which the paper's earlier protocol defines as being "logically accurate and semantically equivalent to the formal statement"; the check itself does not restate it. "The average success rate evaluated by human experts is 0.72", with "inter-rater Fleiss' Kappa ... 0.3730" (fair agreement). On 20 theorems from the "basic" test set (drawn from Mathlib's files on "fundamental concepts") the rate was 0.875; on 40 from the "random test/train set" it was 0.575 (p = 0.0099 by an unstated test). That pool had been filtered: items with file-local lemmas and items under length thresholds were dropped, and some "evidently incorrect" renderings were removed by hand, so 0.575 is probably optimistic. All four raters raised the same two problems: "incompatibility of certain theorem statements for informalization due to their topics or settings" and "individual subjectivity in determining the condition constraints that need to be specified in natural language". The overall 0.72 does not follow from 20 and 40 samples at 0.875 and 0.575 (that gives 0.675); it matches their unweighted mean `[our arithmetic]`.
- In LeanSide (2026, M3), each student step was formalised in Lean and the Lean claim rendered back into prose by a model. Experts traced unfaithfulness to the rendering step in 4 of 1,159 steps (in 1 case to the rendering alone); nearly all unfaithful cases arose in formalisation. These are elementary propositions from a linear-algebra course, judged against the student's intended meaning, and the model is not named.
- Older figures, on textbook and competition statements, not library ones: 29 of 38 Isabelle statements, selected by an expert, came out "more-or-less correct" in 2022 (field K's K1); 62.3% of ProofNet informalisations were acceptable to one grader (field E's E19).
- The large informalised corpora built for search and training carry no measured fidelity: MMA (332,000 Isabelle and Lean statements; its authors call the renderings "noisy approximations"), Herald (580,000 statement pairs), and the corpora behind two Mathlib search engines (LeanSearch; Lean Finder, 244,521 statements). Lean Finder's own user study measured retrieval, not fidelity.
- No independent, human-rated fidelity figure for 2025–2026 models on library statements was found, after searches by four agents (section 8.2).

**Bears on.** Q99 (blocking), P4, H10, P3.

**Means for Archē.** Generating the sentence from the formal statement moves the error from the formal side to the sentence the learner reads; it does not remove it. A random sample of library statements was harder than the library's basic ones, and experts disagreed about which conditions a sentence must state, so any check needs a written house standard of what a faithful sentence includes `[our own inference]`. Option (c) as the case study frames it, generation from Archē's own readable formal statements, is untested; elementary statements rendered well in one system. The same figures are also the error rate of the back-translation step in Q99's option (b). Field E's conclusion stands: state fidelity as its own claim and say which check stands behind it.

**Confidence.** Low to medium: one 2024 study of 60 filtered statements with a 2024 model; one 2026 system on elementary statements; newer models may do better on library statements, and no study measures them.

`[observation (expert ratings of model output); other: Lean experts, background not given (four raters, 60 statements); other: an expert group of two researchers and an instructor (LeanSide); bears on Q99, P4, H10, P3; sources FormL4, LeanSide2026, MMA2023, Herald2025, LeanSearch2024, LeanFinder2026; K1 and E19 for the older figures]`

#### M3. Under a green check, students missed some misreadings even with the proved claim shown back; their confidence grew from checking each rendered step, not from the green mark

**Found.** LeanSide (2026) checks students' prose proof steps by turning each into Lean, proving it, and showing a model-written rendering of the Lean claim beside the student's step, marked green when proved; it also asks students to click "this is what I meant" or "not what I meant" for every step before submitting. In 23 analysed think-aloud sessions with students of an advanced undergraduate linear algebra course (21 undergraduates), none able to write Lean:

- An expert group judged "18/1038 (2%) of correct steps and 22/117 (18%) of incorrect steps are unfaithful": the Lean claim did not preserve what the student wrote. Most came from formalisation. In 12 cases the system auto-corrected a small error of the student's, such as a missing transpose, and showed the corrected claim; in 11 iterations students found their own error by noticing that difference.
- "We observed three cases in which students did not notice that a claim was unfaithful, all of which led to unproductive iterations ... Students typically paid more attention to gray steps with error messages and revised those steps first, as a result, they sometimes missed the unfaithful claims", usually when the system "proved an unfaithful claim and marked the step as correct". Separately, students matched the experts on 83% of unfaithful steps; the paper does not reconcile the two, which count different units.
- The confirmation click was used late: "Students usually checked every step only after resolving all error messages ... participants sometimes ignored unfaithful interpretations during intermediate iterations". The authors considered requiring confirmation before showing any mark, and set it aside: renderings "often differ from the student's original wording even when they are faithful", so it "could become tedious", and each rejection forces a slow regeneration.
- On trust: "when the system displayed a whole proof as verified for a proof that students were not confident in, their confidence did not immediately increase. Instead, confidence increased substantially as students checked whether each step matched their intended meaning."
- When asked to open the Lean code after a five-minute introduction, "20 of 23 students said it was useful to know that code existed behind the feedback, but that reading the code did not give them additional information they needed"; one said "I trust the system more because I know there is code behind". Three used comments inside the Lean code; one found that a verified step was true only because "both sides reduced to 0 = 0".

Other sources. The authors of a 2026 study of proofs backed by generated Lean warn, untested, that "the interface's formal backing may lend such errors unwarranted credibility". In a rating study of 11 Cambridge mathematics students and post-docs, told that the Lean proof "had been checked by Lean", participants were less confident in it than in the prose proofs, and three said Lean "might have bugs"; unfamiliar syntax and ceiling effects confound this, and it points against over-trust, not towards it. Field H's AI26 holds the wider evidence on what labels do to belief.

**Bears on.** P4, H20, H10, H22, P3; Q99, Q101.

**Means for Archē.** If Archē checks a learner's proof by formalising it (H20), "correct" certifies the machine's reading of the step. Showing back, in words, what was proved is necessary but in the one study not sufficient: misreadings slipped through once a step turned green. Requiring confirmation at each step before any mark is untested and may be tedious `[our own inference, following LeanSide's authors]`. Checking by formalisation also needs a model at each learner step, which sits against P3 (AI spent when a unit is made) and costs money at use `[our own inference]`. Reading the formal code added little for most students; whether knowing it exists adds unearned trust is open (one student said it raised their trust; confidence in the study rose through step checking) `[our own inference]`.

**Confidence.** Low: one observational study, 23 students at one university, no comparison group, double-coding of 6 sessions with no agreement figure; some of the paper's counts do not add up as printed.

`[observation (think-aloud sessions and interviews); other: students of an advanced undergraduate linear algebra course (23 analysed: 21 undergraduates, 14 computer-science majors); other: mathematics students and post-docs (11, Cambridge) for the confidence ratings; bears on P4, H20, H10, H22, P3; sources LeanSide2026, Explorable2026, Ayers2021; AI26]`

### B. What formal libraries do and do not hold

#### M4. Mathlib rarely states a proof's idea, though long proofs often carry comments; readers value both what formal proofs supply and what they leave out

**Found.** *What Mathlib holds (our count on the pinned commit; lexical, section 8.3).*
- Of 193,345 theorem and lemma declarations, 2,198 (1.1%) have a comment in the proof. That figure is set by short proofs: 61% of bodies are one or two lines, and 7 of those 118,469 have a comment. By length: 1.7% of proofs of 6–9 lines have a comment, 5.9% of 10–19 lines, 19.6% of 20–39 lines, and 54.6% (504 of 923) of 40 lines or more (an attacker's re-run of our script, which we repeated).
- Of the 1,979 commented proofs whose comments are not only administrative (porting notes, to-do notes), a hand sample suggests about 70% explain a mathematical step or plan (42 of 60) and the rest are about Lean; about 0.7% of all proofs carry a mathematical comment.
- 15.3% of declarations carry a docstring, which in spot checks restates the result in words.
- Of the 8,588 files with a module note, 30 (0.35%) state a proof's idea in their first note by a narrow pattern and 110 (1.3%) by a broad one; the broad pattern over every comment of every kind matches 176 files (2.0% of all 8,730). In a hand sample of 25 of 243 further files matched by looser phrasing ("The proof relies", "The key step"), 11 stated a proof's plan, so roughly 3% of files do in some form. Against these: 852 (9.9%) have "Implementation notes" or "details", and 1,624 (18.9%) "Main definitions".
- Mathlib's documentation rules require a docstring for every definition and major theorem (for definitions, conveying "the mathematical meaning"); its style guide asks a module note to summarise "the main definitions and theorems, proof techniques, etc." and encourages comments in proofs ("even a short sentence communicates much more than an empty line in the middle of a proof ever will!"). No rule requires a proof's idea.
- Mathlib's proof of the case study's theorem (`IsCompact.prod`) has no docstring and no comment. It proves the result by ultrafilters, one of the case study's three proofs (its Proof C), not the tube-lemma route the repository's node teaches; the file's module note lists only Tychonoff's theorem and Alexander's subbasis theorem.

*What maintainers and leading users say it is for.* "The library is not optimised for pedagogy or readability" (Buzzard, 2022). "Mathlib is not meant as an educational project. Its single-minded goal is comprehensiveness and scalability", though it "serves as a resource for teaching" (Kontorovich, 2025). A 2022 forum thread shows a debate, not a consensus: one maintainer wrote "Only a handful of proofs in all of mathlib even approach readability" and proposed that longer proofs carry "human readable comments explaining the proof structure in informal text, at least every few lines"; another contributor: "we're basically writing a giant textbook and readability is thus important"; a third: "mathlib proofs aim to be at a higher level than just what comes after the :=, and instead it's in the statements of all the lemmas".

*What readers said.* One study set a Lean proof, a machine-written prose proof and a textbook proof of the same statements before 11 Cambridge mathematics undergraduates, master's and doctoral students and post-docs (10 with no prover experience; three elementary lemmas; ratings from 1 to 5, not a comprehension test). Asked what makes a proof understandable, 6 said "it provides intuition or a sketch of the proof", 4 "it emphasises the key difficult steps", 4 "it clearly references lemmas and justifications", 3 "each step is easy to check", 3 "it is aimed at the right audience", 2 that it "hides bits that don't matter", and 2 that it explains "inspired steps" such as the choice of ε; 4 said a proof easy to check is not thereby understandable. The author concludes that "signposting and getting the right level of detail are the most important aspects". Formal proofs supply cited lemmas and justifications by construction, and automation hides trivia; they omit the sketch, the key step and the motivation `[our own inference]`. The Lean proof was rated less understandable than the prose on two lemmas, and more on the third, where each line of a chain of equalities carried its reason (with ceiling effects). The author built the system, chose and edited every proof, and calls the quantitative part "fairly informal". Four Coq users interviewed in 2023 "tended to define understanding a Coq proof in terms of whether they could write a pen-and-paper version capturing the core ideas".

*What mathematicians and formalisers testify.* Around a proof's deductive core lies "a penumbra of heuristic, empirical, or metamathematical reasoning around this core which provides valuable information on why the argument works, whether it extends to other contexts, what the motivation is for pursuing these questions, and how one might reconstruct the argument from more basic principles"; human-written proofs "tend to provide this penumbra organically", while an AI trained only on formal correctness "could produce 'odorless' proofs" (Klowden and Tao, 2026). Buzzard calls an automatic port of a proof to Lean "tens of thousands of lines of completely unmotivated primitive code ... imparting no information whatsoever to the human reader other than the fact that the theorem was true". Scholze, as Granville reports, "cannot read the formalized proof". Five mathematicians whose result an AI found and Lean certified wrote: "we did not feel that we had a proof of this theorem". Insight from formalisation is reported by those involved in it: Scholze, who did not formalise himself, gained understanding through the formalisers (Avigad; Granville). Massot adds that the clarity formalisation forces "can also become part of the end result", in abstractions that live in the finished library. No source found reports a reader gaining insight from reading a finished formal proof (searches in section 8.2). Aberdein: that every proof has a derivation "does not entail that knowing a proof has any connection to knowing a derivation".

**Bears on.** P5, H5, H6, H3, P3, H11, H10, H1.

**Means for Archē.** The formal library is a source of statements, names, dependencies and a check of proof, and, in its long commented proofs and few proof-idea notes, of raw text an author can rewrite. It is not a source of proof ideas, motivation or the "where else" of a technique; those must be written, by people or by AI at authoring time, and reviewed (P3, P5). H11's fallback "start from Mathlib" buys statements and checks, not teaching text `[our own inference]`.

**Confidence.** High on the counts. The proof-idea figures are lexical estimates that miss other wordings and include some false matches; they are likely undercounts, about 1–3% and most likely near 3%. Medium that formal proofs lack part of what readers need: testimony is mostly consistent, with dissent among contributors on whether proofs should be readable; the one rating study is small, self-rated and run by the system's author.

`[observation (our count; a rating study); expert testimony; other: mathematics students and post-docs (11, Cambridge); other: Coq users (4 doctoral students, software verification); other: Mathlib, no people; bears on P5, H5, H6, H3, P3, H11, H10, H1; sources MathlibPinned, MathlibDoc, MathlibStyle, Buzzard2022, Kontorovich2025, ZulipPretty2022, Ayers2021, ShiPierceHead2023, KlowdenTao2026, Granville2023, DeDiosPont2026, Avigad2023, Massot2021, Aberdein2019]`

#### M5. Library proofs are shaped for a large, reusable, checked library: short, split into general lemmas, with steps closed by automation, and sometimes by another route than the one taught

**Found.**
- *Shape.* In a February 2026 snapshot of Mathlib, 55.1% of 170,985 theorems were proved in term mode and 44.9% by tactics. Tactic proofs had "median 2, mean 4.1" steps; "single-step proofs (by simp, by exact ..., etc.) account for 39.2%", and "only 9.4% require ten or more steps"; a step is one tactic invocation, so a `rw` with several lemmas counts once `[our reading]`. The authors: "the library favors fine-grained decomposition into small lemmas over long monolithic proof scripts". Contributors give the reasons as maintainability, generality and reuse ("the statements of all the lemmas"; "comprehensiveness and scalability"), not anything Lean requires. 74.2% of the dependency edges the compiler records are "invisible in the source code" (instances, coercions, notation); "the dependency network the compiler records is not the one mathematicians work with" (Li and others, 2026).
- *Route.* Two cases were found. Mathlib proves the case study's theorem by ultrafilters, a human route (the case study's Proof C) but not the tube-lemma route the repository's node teaches (M4; case study F1). Massot describes Mathlib's Heine–Cantor proof as "essentially Bourbaki's proof, but turned into a computation using a lot of algebraic structure instead of lots of sentences", and counts that a gain. No count exists of how often Mathlib's route differs from the usual textbook route.
- *Automation.* A contributor: "When I read simp only [foo, bar, baz], I have no idea what happened". The style guide does not ask for a final `simp` to be expanded into its full lemma list, so as not to "drown the useful information of what key lemmas were added ... in a sea of basic simp lemmas". Contributors disagreed whether explicit rewrites are more brittle than `simp`: one held they make proofs "longer and more brittle", another that "a big simp can be traumatic to fix". The authors of a focus-group study of KeY and Isabelle users, people writing proofs, concluded that "users may lose the comprehension of the proof by applying automatic strategies". In a four-person Coq pilot, three readers rewrote automated steps by hand to look for a planted bug; two found it, and the fastest (about three minutes) did not de-automate; the bug was in a definition. The authors: "the automation of the proof script often stood in the way".
- *Length.* Formal text runs longer than informal text: compressed, 3.1 to 4.1 times in Wiedijk's three measurements; "3–6" in other reports with mixed units; about 20 times by line count when the source only sketches, which its authors put down partly to a concise source and partly to "our proof style is more prolix than is strictly necessary". One Lean measurement gave 5.12 with comments and 3.42 without.

**Bears on.** P8, H10, H5, P6; Q102, Q125.

**Means for Archē.** A step-by-step rendering of the library's proof would be long, would follow the library's route, and would skip what automation closed. Where the library uses another route than the taught proof, Archē must formalise the taught proof itself to check it, step-aligned and with automation limited (P8; field K's K3; case study F1). Mathlib's habit of small named lemmas may suit a grain counted in named lemmas (M6) `[our own inference]`. The compiler's dependencies of a proof can check a hand-written prerequisite list only for that formalised proof, and are mostly infrastructure `[our own inference]`.

**Confidence.** High on shape (counts and primary texts). Medium on route (two cases) and on what automation does to readers (testimony and a four-person pilot).

`[observation (library statistics; a four-person pilot; focus groups); expert testimony; other: Mathlib, no people; other: Coq users (4 doctoral students), KeY and Isabelle users (12, mostly master's and doctoral students); bears on P8, H10, H5, P6; sources Li2026, MathlibPinned, Massot2021, ZulipPretty2022, MathlibStyle, Kontorovich2025, Beckert2014, ShiPierceHead2023, Wiedijk2000, Dzamonja2020, ZulipDeBruijn2020]`

### C. Grain, displays and techniques

#### M6. No step size suits every reader: students' own steps were mostly one to three uses of a named definition or lemma, tutors disagreed even on single steps, and no presentation grain was tested on readers

**Found.** The Saarbrücken DIALOG project studied step size in proof tutoring. Its unit is the *assertion-level step*: one application of a named definition, lemma or theorem (one such step equalled six natural-deduction steps in their example). The steps were reconstructed by search for each student utterance, not read off a proof.
- *Students' own steps* on binary relations "generally corresponded to one, two or three assertion level proof steps and very seldomly to four or more" (no counts given). This describes what students wrote, not what tutors accepted.
- *Tutors.* Four expert tutors judged steps of a single assertion-level inference "of appropriate size in 93%, 69%, 83% and 96% of the cases"; "when the bias towards the 'appropriate' class is accounted for, agreement between tutors is moderate". The kappa is in a 2011 book not obtained. In one worked figure a tutor rated a single-inference step "too small" and a three-inference step "too big".
- One mathematician judged 135 steps randomised to one, two or three inferences; classifiers matched his labels at kappa 0.57 to 0.68 (classifier against one judge, not agreement between people).
- On 47 correct steps from dialogues that contained at least one step labelled too coarse or too detailed (11 too coarse, 1 too detailed), two one-rule predictors of "too coarse" fitted: more than one concept "not previously used" by the student, or more than three assertion-level steps. The authors: the rules are so simple "owing to the fact that our sample was rather small".
- On 20 student steps reconstructed in two logical calculi, counting natural-deduction steps "alone appears to be insufficient to distinguish between the three granularity classes".
- Two presenters that adapt the grain of a proof to a model of the reader (P.rex, 2001; granularity-adaptive presentation, 2009) report no test with readers in the papers read; the 2009 paper's future work is evaluation against tutors' judgements.

Readers of generated proofs disagreed too. Of the 11 Cambridge raters, by the thesis author's paraphrase, 2 wanted one rewriting done in one step and 2 in two steps; on how a proof chose its ε, 2 preferred the generated proof's justification, 2 preferred it only for teaching, and 2 preferred none. Blog readers of a program's write-ups in 2013 criticised it for spelling out how it found its δ and for not restating the target after expanding a definition. Nine people who translated 14 Nuprl proofs of integer arithmetic, from a library built for readability, into English mapped 64% of the step-to-sentence pairings one to one (180 of 280). Intermediate and expert HOL users grouped the tactics of their own proof search into "contexts" of about three (2.92 over all steps tried; 2.76 in final proofs, our count from the paper's table).

**Bears on.** H15, H22, P5; Q13.

**Means for Archē.** The size of a step is relative to what the learner already knows, so a lesson's grain is a function of the profile, not of the unit `[our own inference]`. A count of named lemma uses per step could serve as a grain measure on Archē's own step-aligned proofs, where each step names its lemma; on Mathlib proofs, automation hides lemma uses and the count would not match the DIALOG unit `[our own inference]`. The two one-rule predictors are hypotheses to test, not a rule.

**Confidence.** Medium on what tutors judged about single-inference steps (several small studies in one project, elementary set theory and relations); none on what grain helps a reader learn.

`[observation (tutors' and one mathematician's judgements of steps; a translation corpus; expert users' self-reports); other: university students with at least one mathematics course (37, Saarland); other: expert tutors (4) and one mathematician; other: mathematics students and post-docs (11, Cambridge); other: people familiar with formal languages (9); other: HOL users (7); bears on H15, H22, P5, Q13; sources SchillerBenzmuller2009CSEDU, Autexier2012, Schiller2008, SchillerLPAR2006, SchillerBenzmuller2009SEKI, Fiedler2001, Ayers2021, GG2013, HollandMinkley1999, Aitken1995]`

#### M7. Displays built on formal proofs: one short positive test of worked examples computed from a hidden formal proof, one null test of expandable displays, and testimony, mostly from one proposer, that the formal layer should stay hidden by default

**Found.**
- *Worked examples from a hidden formal proof.* Explorable Proofs (2026) generates a Lean proof behind a written proof. From it, the interface shows worked examples of each step on inputs the reader chooses, a slider for the theorem's input, links between dependent steps, and flags where a proof breaks; values come from Lean, and the example text from a language model's templates. Readers never see Lean. In a within-subject study, 16 computer-science bachelor's students, with two 15-minute tasks on short number-theory proofs, answered comprehension questions better with it than with the written proof plus a chatbot (mean 2.59 against 1.67 on a 0–3 scale, 64 answers each; one blind grader, no reliability figure). On ordering the proof's steps they did no better (59.0% against 63.9%, p = .689). Testing was immediate. The authors name novelty, the concision of examples against chatbot answers, and "velocity of interaction, rather than the formal backing per se" as possible causes, then argue that "interaction volume and formal backing are not competing explanations but one mechanism". Correctness of the generated Lean was characterised on one study proof (19 of 22 dependency links recovered), and prompts were adjusted by hand for one task.
- *Expandable displays.* 173 crowd workers on Prolific read four logic proofs (description logic, nonsense words, made by hand in both forms) as a tree or as linear text, each static or interactive; the interactive versions started collapsed and opened on click. There was no difference in comprehension or ratings, under a floor effect the authors state (mean 2.36 of 12); participants ranked trees higher, with very small effects.
- *What expert users look at while proving.* Seven intermediate and expert HOL users, each proving one list-induction theorem, said the current goal was a cue for 79% of their steps and past subgoals for 12%: "There is less evidence in favour of a proof tree representation of the proof state, at least for problems of similar complexity to the example proof we studied." In an observation study of 30 proof-assistant users at work, the authors describe proof states as "unwieldy and confusing for those who are not already fluent" (one user had 44 lines of context, few relevant).
- *Testimony.* The proposal of a document in which the reader expands or collapses detail over a formal proof traces mostly to Massot: Buzzard points to him, Avigad describes his demonstration, and a 2025 survey describes his converter from Lean to interactive prose, with no evaluation; Tao makes the same proposal for "future mathematical textbooks". Massot adds that this information "is not meant to be thrown to the reader by default. That would be overwhelming and not useful at all", and limits the idea: step detail "is the most important one for very elementary mathematics", while "in advanced mathematics ... The first issue is to understand precisely what is claimed".
- *Wave reports.* Field B's B1: no tested layout beat linear text. B2: proof commentary available on demand gave the same immediate comprehension as a plain proof and worse retention two weeks later, and readers put less effort into the text when commentary was available.

**Bears on.** H19, H14, H15, P5; Q158.

**Means for Archē.** The one form with a positive test is worked examples on chosen inputs and dependency links computed from a formal proof, tested against a chatbot, at once, on computer-science students. Expand-and-collapse detail was tested once, outside mathematics, with no difference found; on-demand commentary once harmed retention (B2). Showing learners Lean itself, or proof trees, has no support. Linear text with optional computed aids is a candidate default, untested beyond the hour `[our own inference]`. For adults in advanced mathematics, what most needs opening may be the statement, its assumptions and notation rather than finer steps (Massot's testimony).

**Confidence.** Low: one controlled study of 16 students, one null study outside mathematics, and testimony largely from one proposer.

`[controlled study (within-subject, immediate); controlled study (crowd workers); observation; expert testimony; undergraduates (16, computer science); other: crowd workers on Prolific (173, logic proofs); other: HOL users (7), proof-assistant users (30, mostly doctoral students); bears on H19, H14, H15, P5, Q158; sources Explorable2026, Alrabbaa2021, Aitken1995, Shi2025QED, Massot2021, Buzzard2022, Tao2024MAP, Avigad2023, TranMinh2025; B1, B2]`

#### M8. No technique label read off formal proofs has been validated against human labels; the nearest measure is of route, not technique

**Found.**
- In Mathlib, three generic tactics (rw, simp, exact) make up 38.5% of 325,454 tactic uses, and the top ten 67.0%. The authors call a namespace's tactic mix "a proof-strategy fingerprint" but validate it against no human judgement (Li and others, 2026).
- In Isabelle's libraries, simp, auto and rule make up 59.1% of the proof-method uses a recommender was trained on. It matched the method library authors had typed for simp 58% of the time at first guess, and for the `induct` method 0% at first guess (27% within five). Its labels are what authors typed, not judgements of technique (Nagashima and He, 2018).
- A tool that clusters Coq proofs found the tactic-only version limited: "the essence of a Coq/SSReflect proof is not fully expressible by a sequence of applied tactics. The definitions, types, and shapes of auxiliary lemmas used in a proof can be much more sophisticated and conceptual than a proof script calling them". The 2014 version adds features from definitions, types and lemma statements; its one worked case found a telescoping strategy in a lemma whose statement hides it, judged by the authors; whether a cluster is "interesting" is "left to the user's judgement" (Heras and Komendantskaya, 2014).
- Field H's AI16 reports, from a single-author preprint not opened here, that three topology mathematicians judging which of two Lean proofs takes the "less standard route" agreed at kappa 0.519, and that a signal read off the formal proofs (which library results each uses) agreed with their majority on 69.7% of pairs (a model, 78.9%; intervals overlapping). That measures route, not technique.
- No study was found that labels formal proofs with human-recognised techniques and measures agreement with tactics or mined patterns, after two targeted searches by one agent of this session and three by an attacker, and searches by two agents of field H.

**Bears on.** H3, H20, P6; Q25 option (b), Q95.

**Means for Archē.** A formal proof supplies the lemmas it cites and a coarse kind of move (rewrite, case split, induction); a signal from cited lemmas has one weak measured agreement with mathematicians on route. The techniques of H3 must be tagged by people or by AI at authoring time, with agreement measured `[our own inference]`.

**Confidence.** Medium on the absence; high on the frequency figures.

`[observation (library statistics; a recommender's agreement with authors' choices); expert testimony (tool authors); other: Mathlib and Isabelle libraries, no people; mathematicians (3, via AI16); bears on H3, H20, P6, Q25, Q95; sources Li2026, NagashimaHe2018, HerasKomendantskaya2014; AI16]`

### D. Machine-found proofs, and the evidence base

#### M9. Raw machine-found proofs are hard to read, as library proofs often are; making them readable has been partly human and partly tool work, and no reader has rated the tools' output

**Found.**
- *AlphaProof (Lean).* Its released solutions (2024) carried comments added by people: "We did those. The proofs can be a bit annoying to understand otherwise." A Mathlib maintainer: "Those formalized proofs are so incredibly ugly ... there are single proof steps where I have no idea what it's even doing".
- *AlphaGeometry* (a dedicated geometry engine, not a proof assistant). Its solutions were turned into prose by "a simple template" and graded for scores by one coach, who said on the developer's blog that "its output is still human-readable". The paper calls one solution "extremely tedious to a human reader ... much less readable and much less intuitive than coordinate bashing", and suggests that "a high-level proof outline, can improve readability".
- *Equational Theories Project.* It settled 22 million implications with human and automated proofs, all checked in Lean. It lists "converting a computer-generated proof into a human-readable format" among human tasks; a `calcify` tactic turns one prover's proofs into "a more human-readable form"; and it is "possible" that early automation settled implications "that had more interesting human-readable proofs".
- *Tools.* An automatic shortener cut prover proofs from 62 steps to 20 on one challenge and from 6.6 to 4.5 on average over 1,431 problems; its authors conclude that "proof automation and readability can go hand in hand", with step count as their only measure. Proof-Refactor (2026) restructures generated Lean proofs automatically; its language-model judge agreed with a human review on 75% of 28 sampled problems. Isabelle's Sledgehammer turns automated prover proofs into structured Isar proofs aimed at legibility (Blanchette and others, 2016; search snippet only). No person rated any of these outputs for readability in what was read.
- Buzzard's account of an automatic port (M4) and the warning of "odorless" proofs (M4) point the same way. An audit of AI-written Lean proofs (Ilin and others, 2026, abstract only) states that "kernel acceptance alone cannot guarantee that generated mathematics is readable, modular, or mathematically insightful".

**Bears on.** H8, P3, H10.

**Means for Archē.** Raw formal output, machine-found or human-written (M5), is not teaching text. Once a proof is rewritten and reviewed, who first found it matters little; whether machine-found proofs take less illuminating routes rests on testimony only `[our own inference]`. Tools that shorten or restructure proofs may cut authoring work, but none has been rated by readers.

**Confidence.** Low to medium: testimony mostly negative, mixed for AlphaGeometry; no measurement of readers.

`[expert testimony; observation (step counts; one LLM judge against a human review); mathematicians and Lean experts; other: prover outputs, no readers; bears on H8, P3, H10; sources ZulipIMO2024, ZulipAlphaProof2025, AlphaGeometry2024, ETP2025, Krympa2026, Fu2026, Blanchette2016, Buzzard2022, KlowdenTao2026, Ilin2026]`

#### M10. Among the sources read, the evidence about learners is thin, short and about other people

**Found.** No source read measured what anyone learned, beyond the same hour, from an explanation derived from a formal proof. Among the sources read, the populations were: 16 computer-science undergraduates (immediate test; M7), 11 Cambridge mathematics students and post-docs (self-ratings; M4), 23 linear-algebra students (think-aloud, no comparison; M3), 173 crowd workers (logic, not mathematics; M7), 37 Saarland students (tutorial dialogues, language only; M6), 4 Coq doctoral students (a pilot; M5), and 12 ninth-graders using a geometry tutor built on an automated prover, not a proof assistant (a same-session pre-test and post-test with no control group and an unexplained statistic). Two studies not opened may be exceptions: classroom experiments with Lurch, and an eye-tracking study of students reading formal proofs about algorithms (section 5). No evaluation of the Natural Number Game was found. A 2025 survey of proof assistants in teaching finds evaluation of their didactic impact "still at its debut"; field E's E20 holds two small classroom comparisons with Lean, and field B's B17 finds no controlled study of proof skill beyond about three weeks. No study of adults who study for years was found (searches in section 8.2).

**Bears on.** H19, H20, H22, and every finding above.

**Means for Archē.** Learner-facing choices in this field (grain, displays, generated explanations, showing the formal layer) must be settled by prototypes with delayed tests; the literature supplies leads and one warning (B2), not answers `[our own inference]`.

**Confidence.** Medium on the absence.

`[observation of the literature; populations as listed; bears on H19, H20, H22; sources Explorable2026, Ayers2021, LeanSide2026, Alrabbaa2021, WangSu2015, TranMinh2025; E20, B2, B17]`

## 3. The case study's questions

Ten questions are routed to field M (case study 5.14); Q99 blocks the design.

| Question | Verdict | Evidence | Leaning |
|---|---|---|---|
| **Q99 (blocking)**: what checks that the sentence a learner reads says what the formal statement says? | in part | Option (c): four experts rated 0.575 (probably optimistic) of model renderings of a filtered random sample of Mathlib statements a success (undefined in the check; elsewhere semantic equivalence), 0.875 of basic ones, kappa 0.37 (2024); renderings of elementary course statements were rarely at fault in one 2026 system; large generated corpora are unmeasured (M2). These are also the error rates of the back-translation step in option (b). Under a green check with the claim shown back, students missed some misreadings (M3). (c) as framed, generation from Archē's own readable formal statements, is untested. Field E holds (a), (b) and (d). | (c) only as a draft followed by a separate check; (d) stays the honest default until a check is in place |
| Q102: what "machine-checked" means for a proof when the library proves the statement another way; tying a formal proof to the text step by step, and for which proofs it is worth the cost | in part | Generating text from a formal proof (option c) produced errors its makers did not report and reads "closer to formal language" (M1); step-by-step rendering needs a template per tactic, "extremely time-consuming"; the library's proof can take another route (M5); automation blurs steps (M5), as (b)'s stated risk says; the one step-aligned formalisation is in field K (K3). No cost figure for (b), and no answer to "for which proofs". | (b) Archē's own step-aligned formal proof, automation limited, with the prose written and reviewed |
| Q101: is a content state per unit or per claim; what "machine-checked" can mean for kinds that are not formal statements | in part | Prose generated from a checked proof is not checked (M1). Option (d) mapped claim by claim, as LeanSide does, produced unfaithful mappings that students sometimes missed (M3). | (b) per claim; (d) only for proof prose written against Archē's own step-aligned formal proof and reviewed, never for generated prose; (e) for glosses and techniques |
| Q13: is a proof one unit with variant steps, assembled per learner, or one unit per fixed text? | in part | Grain should follow the learner (M6), which favours (a); every assembled text needs checking (Q13's own cost; M1 only by analogy, since M1 concerns model-generated text). No reader study of either. | Undecided: (a) restricted to choosing among reviewed variants per step fits both; otherwise (b) as an interim |
| Q25: who tags proofs with their moves, and in what vocabulary? | in part | Tags read from formal proofs (option b) have no validated technique labels; generic tactics dominate (M8). For (a), AI tagging of course items agreed with experts on a third to a half (AI16); untested for proofs. | (a) by elimination, with agreement measured |
| Q63: what gate prose that no machine can check must pass | in part | Generated proof text was judged accurate by its makers and found faulty on closer reading by others near the work and by this report's agents (M1); this concerns generated proof prose, not heuristics. The "penumbra" of motivation and heuristics is what formal checking leaves out (M4). No gate for heuristics was found tested. | (c) or (b), untested; (c)'s reviewer time (Q100) unresolved |
| Q124: what contract of notation makes independently written pieces read as one text? | in part | Generation from one formal source carried a consistent but formal-flavoured style, with formal names leaking into formulas "often" (Herald, M1); the one rating study aligned variable names across its three proofs by hand (Ayers2021, §6.2). No evidence on the cost of any option. | No option favoured |
| Q125: what checks that nothing is missing from a "to read this you must know" list? | in part | A formal proof's dependencies can check the list only for that formalised proof, and most compiler edges are infrastructure (M5; E7). | (a) as a check for formalised proofs only |
| Q158: is a proof shown as linear text, an outline, or both? | in part | No field M source tested a head summary or a level-by-level outline. Worked examples and links computed from a formal proof, beside linear text, beat text plus a chatbot at once (M7); expandable displays showed no difference outside mathematics (M7); on-demand commentary harmed retention (B2); B1 found no layout better than linear text. | (a) or (b) by default on B1's grounds, with optional computed aids; (c) and (d) untested in mathematics |
| Q62: how are the false beliefs an explanation invites found and recorded? | in part (precedent only) | Mathlib keeps formal counterexamples outside the library proper (`Counterexamples/`, 31 files at the pin, among them the Sorgenfrey plane: a product of normal spaces need not be normal), a working precedent for option (b)'s pairs and their home; nothing found on how an explanation's invited false beliefs are found. | (b) has a precedent; finding the beliefs is untouched |

Two questions not routed here are touched: Q95 (recognising techniques in a learner's proof) gets no support from formal checking (M8; K3), and Q98 (what a passing formal exercise shows) gains M3's point that the learner may not see what was proved.

## 4. What the evidence says about each hypothesis

| Hypothesis | Verdict from this field | Findings |
|---|---|---|
| H1 (understanding as fluency and connections) | Sharpened: readers place understanding partly in the sketch, the hard step and the motivation, which formal proofs omit (testimony and one small rating study). | M4 |
| H3 (techniques) | Sharpened: technique units and "where else" links must be authored; formal proofs give no validated technique tags. | M4, M8 |
| H4 (kinds, including counterexamples) | Weak precedent: Mathlib keeps formal counterexamples as their own files. | Section 3 (Q62) |
| H5 (many proofs and explanations) | Supported in need: the formal library gives one proof, sometimes by another route, and few explanations; Archē must supply both. | M4, M5 |
| H6 (idea and packaging) | Sharpened: a formal proof makes the logical packaging explicit (contradiction and contraposition are tactics) but does not state the idea; the idea must be written. | M4 |
| H8 (who produced a proof does not matter) | Sharpened: raw formal output, whoever produced it, is not teaching text; once rewritten and reviewed, provenance matters little; whether machine proofs need extra checking is disputed (AI17). Automatic shortening exists (step counts only). | M9 |
| H10 (checked against Lean) | Sharpened: the check does not pass to generated prose, nor to written prose unless it is aligned step by step with Archē's own formal proof and reviewed; the learner's sentence needs its own check. | M1, M2, M3, M4, M5, M9 |
| H11 (sources; formal fallback) | Sharpened: a formal source supplies statements, checks and some raw text, not teaching text. | M4 |
| H14 (any order) | Untested here. | M7 |
| H15 (unlocking) | Untested here; opening background in place (prerequisites shown on demand) is proposed by formalisers and not tested; step grain depends on what is known. | M6, M7 |
| H19 (study in Archē; interface out of the way) | Weakly supported for hiding the formal layer by default. | M7, M10 |
| H20 (the system checks proofs and recognises techniques) | No support from formal checking for "recognises its techniques" (an absence, M8); where recognition would rest on a formal check, field K's K3 argues against it. Checking by formalisation needs the proved claim shown back, and even then misreadings slipped through. | M3, M8, M10 |
| H22 (faithful profile) | Sharpened: a step's right size depends on the profile; a green formal check is not evidence that the learner meant what was proved. | M3, M6, M10 |
| P3 (AI spent at authoring) | Consistent for generating and reviewing explanations at authoring; in tension with checking learners' proofs by formalisation, which needs a model at each step. | M1, M2, M3, M4, M9 |
| P4 (three content states) | Sharpened: "machine-checked" belongs to the formal object; prose needs its own state, per claim or none (Q101 b or e). The one possible exception is proof prose written and reviewed against Archē's own step-aligned formal proof, whose claims map to checked steps (Q101 d); generated prose never qualifies. | M1, M2, M3 |
| P5 (one thing of one kind; computed lessons) | Sharpened: explanations attached to units cannot come from the formal library; assembled lessons are new text; grain varies by learner. | M4, M6, M7 |
| P6 (checkable reasons) | Sharpened: formal dependencies and tactics check cited lemmas, not reasons, and are mostly infrastructure. | M5, M8 |
| P8 (alternative formal proofs in Archē's project) | Supported where the library's route differs from the taught one, as for the case study's theorem. | M5 |

No evidence here bears on H2, H7, H9, H12, H13, H16, H17, H18, H21, H23 to H27, P1, P2, P7 or P9.

## 5. What was left out, and follow-ups

**Left out.**
1. Systems in which the checked text is itself readable prose (Naproche, Lurch, controlled languages such as Verbose Lean, Diproche, Waterproof) as library formats. Field E listed this as its follow-up 5; this session read only what bears on M3 and M7.
2. Automatic legibility of prover output: the full Sledgehammer paper (M9 uses a search snippet only), and Mathlib's `#explode` proof table (field E's E6).
3. LeanAide (one query, nothing evaluated found) and displays with no reader evaluation (Paperproof, Alectryon, ProofWidgets).
4. Tactic prediction as a field (TacticToe, Tactician, CoqGym) and proof planning (Bundy): recalled, not opened.
5. Readable proofs in geometry beyond AlphaGeometry (the area method and its readability measures), and the 12-pupil geometry pilot's test materials.
6. Isar and Mizar as readable proof languages: no reader study was opened; Zammit's 1999 thesis on the readability of machine-checkable proofs and a TUM Isar thesis with "Experiments on human-readable proofs" were seen only as citations.
7. Non-English work.

**Follow-ups proposed.**
1. **A measured fidelity rate for informalisation by current models** on Archē's own material: render the formal statements of the case study's cut and their neighbours, and have two people judge each against a written standard. Cheap; it would turn M2's 2024 figure into one for the models Archē would use.
2. **A prototype of confirmation at each step** (M3), with delayed tests, comparing confirmation before any mark against confirmation at the end, and measuring tedium.
3. **A prototype lesson with computed worked examples** over a step-aligned formal proof of the case study's theorem (M7), tested after days, not minutes, against linear text alone.
4. **A grain count in named lemmas** (M6): compute it on Archē's step-aligned proofs and compare with tutors' judgements of the same steps.
5. **Field H:** whether model judges catch the kinds of error M1 found in generated proof prose.

**Sources that matter and could not be read; the owner may want to fetch them.**
- Schiller (2011), *Granularity Analysis for Tutoring Mathematical Proofs*, AKA Verlag: holds the agreement between the four tutors (M6).
- Wemmenhove, Hoofd, Schüler-Meyer and Portegies, "Comparative analysis of student proof structure following the use of Waterproof", to appear in the ThEdu'25 post-proceedings: known only from a citing paper.
- Hentschel, Hähnle and Bubel (2016), an empirical evaluation of two user interfaces of a program verifier (ASE 2016): title only.
- Iannone and Thoma (2023), students' perceptions of Lean: the download returned an error page.
- An eye-tracking study of students reading formal proofs about algorithms (ICSE 2023): two downloads failed.
- The Lurch classroom experiments (Carter and Monks; cited in TranMinh2025): two downloads returned HTML pages.
- Zammit (1999), *On the readability of machine checkable formal proofs*, PhD thesis, Kent: known only as a citation.
- The AlphaProof paper (Nature, 2025) and its supplementary material: recalled, not opened.
- Rav (1999) and Azzouni (2004): known only through quotations.

## 6. Sources and how each was read

"Used in" names findings. Labels are as defined in 1.4.

| Key | Source | How read | Used in |
|---|---|---|---|
| Aberdein2019 | Aberdein, "Evidence, proofs, and derivations", ZDM 51 (2019); arXiv:1904.02593 | read in part (§§1–3, opening of §5) | M4 |
| Aitken1995 | Aitken, Gray, Melham, Thomas, "Interactive theorem proving: an empirical study of user activity", preprint 1995; J. Symbolic Computation 25 (1998) <https://www.dcs.gla.ac.uk/~muffy/papers/jsc_web.pdf> | read in part (§§1, 5, start of 6) | M6, M7 |
| AlphaGeometry2024 | Trinh and others, "Solving olympiad geometry without human demonstrations", Nature 625 (2024); DeepMind blog post | read in part (human evaluation paragraph; Extended Data Figs 2–3; blog) | M9 |
| Alrabbaa2021 | Alrabbaa and others, "In the hand of the beholder: comparing interactive proof visualizations", CEUR (2021) <https://lat.inf.tu-dresden.de/research/papers/2021/AlrabbaaBKKRW21.pdf> | read in part (§§1–6, references skipped) | M7, M10 |
| Autexier2012 | Autexier, Dietrich, Schiller, "Towards an intelligent tutor for mathematical proofs", EPTCS 79 (2012); arXiv:1202.4828 | read in part (§2.1, §3.2, §5) | M6 |
| Avigad2023 | Avigad, "Mathematics and the formal turn", Bull. AMS 61 (2024); arXiv:2311.00007 | read in full by the sweep; re-checked in part (§§12–13) by the deep read | M4, M7 |
| Ayers2021 | Ayers, "A tool for producing verified, explainable proofs", PhD thesis, Cambridge (2021) <https://www.edayers.com/ayers_thesis_final.pdf> | read in part (ch. 6; §§2.5, 3.1, 3.2, 3.6; App. D.3; §7.2) | M3, M4, M6, M10 |
| BarzilayLee2002 | Barzilay and Lee, "Bootstrapping lexical choice via multiple-sequence alignment", EMNLP 2002; arXiv:cs/0205065 | read in part (abstract, §1 opening, §4) | M1 |
| Beckert2014 | Beckert, Grebing, Böhl, "How to put usability into focus", UITP 2014, EPTCS 167; arXiv:1410.8215 | read in full (body) | M5 |
| Blanchette2016 | Blanchette, Böhme, Fleury, Smolka, Steckermeier, "Semi-intelligible Isar proofs from machine-generated proofs", J. Automated Reasoning (2016) | search snippet only | M9 |
| Buzzard2022 | Buzzard, "What is the point of computers? A question for pure mathematicians", Proc. ICM 2022; arXiv:2112.11598 | read in part (§§1.1–1.4, 2, 4.1, 4.4) | M4, M7, M9 |
| DeDiosPont2026 | de Dios Pont and others, "Banach lattices and phase retrieval: a case study for the use of AI in mathematics", arXiv:2608.07396 | read in part (keyword passages) | M4 |
| Dzamonja2020 | Džamonja, Koutsoukou-Argyraki, Paulson, "Formalising ordinal partition relations using Isabelle/HOL", arXiv:2011.13218 | read in part (§6.4, end of §7) | M5 |
| ETP2025 | Bolan and others, "The Equational Theories Project", arXiv:2512.07087 | read in part (abstract, §1, Fig. 4, §7.2.1, §14.1) | M9 |
| Explorable2026 | Kambhamettu, Crichton, Welleck, Goldstein, Head, "Explorable proofs", UIST 2026; arXiv:2604.02598 | read in part (§§4–8; Fig. 5) | M3, M7, M10 |
| Fiedler2001 | Fiedler, "Dialog-driven adaptation of explanations of proofs", IJCAI 2001 | read in part (abstract, §6) | M6 |
| FormL4 | Lu and others, "Process-driven autoformalization in Lean 4", arXiv:2406.01940 | read in part (§§3.1–3.4, footnote 5, App. E, F, H, K, O) | M1, M2 |
| Fu2026 | Fu, Liu, Yuan, Wang, "Proof-Refactor", arXiv:2606.03743 | read in part (abstract, evaluation) | M9 |
| GG2013 | Ganesalingam and Gowers, "A fully automatic problem solver with human-style output", arXiv:1309.4501; J. Automated Reasoning (2017) | read in part (§§1.6, 1.7, 2.7, 3) | M6 |
| Granville2023 | Granville, "Accepted proofs: objective truth, or culturally robust?", arXiv:2305.02115 | read in part (§3, §12) | M4 |
| Hattori2025 | Hattori, Matsuzaki, Fujiwara, "Natural language translation of formal proofs through informalization of proof steps and recursive summarization along proof structure", INLG 2025; arXiv:2509.09726 | read in part (§§1–6; App. A, C, D, E; B partly) | M1 |
| Herald2025 | Gao and others, "Herald: a natural language annotated Lean 4 dataset", ICLR 2025; arXiv:2410.10878 | read in part (§3.1, §4.1.2, §4.2, App. E) | M1, M2 |
| HerasKomendantskaya2014 | Heras and Komendantskaya, "Proof-pattern search in Coq/SSReflect", arXiv:1402.0081 | read in part (§1, §4, §6) | M8 |
| HollandMinkley1999 | Holland-Minkley, Barzilay, Constable, "Verbalization of high-level formal proofs", AAAI 1999 | read in full (references not read) | M1, M6 |
| Ilin2026 | Ilin and others, "It compiles. Now what?", NeurIPS 2026 workshop | abstract only | M9 |
| KlowdenTao2026 | Klowden and Tao, "Mathematical methods and human thought in the age of AI", arXiv:2603.26524 | read in part (§§4.3–4.6) | M4, M9 |
| Kontorovich2025 | Kontorovich, "The shape of math to come", arXiv:2510.15924 | read in part (keyword passages) | M4, M5 |
| Krympa2026 | Kondylidou, Blanchette, Heule, "Tao's equational proof challenge accepted", arXiv:2605.21200 | read in part (abstract, §§1, 7, 8, 9) | M9 |
| LeanFinder2026 | Lu and others, "Lean Finder", ICLR 2026; arXiv:2510.15940 | read in part (abstract, §1, App. B.3, §4.2) | M2 |
| LeanSearch2024 | Gao and others, "A semantic search engine for Mathlib4", Findings of EMNLP 2024; arXiv:2403.13310 | read in part (§3.1, §4, §6) | M2 |
| LeanSide2026 | Guo and others, "LeanSide: a formally verified co-reasoning system for natural-language proofs", arXiv:2610.00760 | read in part (§§3, 4.1, 5, 6, 7.1–7.2, 8 in part, 9.4, 10) | M2, M3, M10 |
| Li2026 | Li, Peng, Severini, Shafto, "The network structure of Mathlib", arXiv:2604.24797 | read in part (abstract, §1, limitations, App. B.2.9, C.2.8–C.2.9) | M5, M8 |
| Massot2021 | Massot, "Why formalize mathematics?", note, 2021 | read in full by the sweep; re-checked in part (§§2–4) by the deep read | M4, M5, M7 |
| MathlibDoc | Mathlib, "Documentation style", retrieved 30 November 2026 | read in full | M4 |
| MathlibPinned | Mathlib at commit 6ebcce37 (the repository's pin): our counts (section 8.3), `Topology/Compactness/Compact.lean`, and the `Counterexamples` folder | read in part (named line ranges); counts over all of `Mathlib/` | M4, M5, section 3 |
| MathlibStyle | Mathlib, "Library style guidelines", retrieved 30 November 2026 | read in part | M4, M5 |
| MMA2023 | Jiang, Li, Jamnik, "Multilingual mathematical autoformalization", arXiv:2311.03755 | read in part (§§1–3, §4 in part) | M2 |
| NagashimaHe2018 | Nagashima and He, "PaMpeR", ASE 2018; arXiv:1806.07239 | read in part (abstract, §I, §VI, Table II) | M8 |
| Schiller2008 | Schiller, Dietrich, Benzmüller, "Proof step analysis for proof tutoring: a learning approach to granularity", Teaching Mathematics and Computer Science 6(2) (2008) | read in part (§3, §6.2, §7) | M6 |
| SchillerBenzmuller2009CSEDU | Schiller and Benzmüller, "Proof granularity as an empirical problem?", CSEDU 2009 | read in part (abstract, §1, start of §2, §5, Fig. 1) | M6 |
| SchillerBenzmuller2009SEKI | Schiller and Benzmüller, "Granularity-adaptive proof presentation", SEKI working paper SWP-2009-01; arXiv:0903.0314 | read in part (abstract, §§3–5) | M6 |
| SchillerLPAR2006 | Schiller, Benzmüller, Van de Veire, "Judging granularity for automated mathematics teaching", LPAR 2006 short papers | read in part (§§1–3) | M6 |
| Shi2025QED | Shi, Torczon, Goldstein, Pierce, Head, "QED in context", OOPSLA 2025 | read in part (abstract, §3.1, §6.2) | M7 |
| ShiPierceHead2023 | Shi, Pierce, Head, "Towards a science of interactive proof reading", PLATEAU 2023 (CMU KiltHub) | read in full | M4, M5 |
| Tao2024MAP | Tao, "Machine assisted proof", preprint, 8 June 2024 (NSF PAR) | read in part (introduction; "Proof assistants" section) | M7 |
| TheoremLlama2024 | Wang and others, "TheoremLlama", arXiv:2407.03203 | read in part (§2.1, for the corpus size) | M1 |
| TranMinh2025 | Tran Minh, Gonnord, Narboux, "Proof assistants for teaching: a survey", ThEdu'24, EPTCS 419; arXiv:2505.13472 | read in part (§§1–3, conclusion) | M7, M10 |
| WangSu2015 | Wang and Su, "Automated geometry theorem proving for human-readable proofs", IJCAI 2015 | read in part (abstract, §1, §3.3) | M10 |
| Wiedijk2000 | Wiedijk, "The de Bruijn factor", note, Nijmegen (undated) | read in full | M5 |
| ZulipAlphaProof2025 | Lean Zulip, "AlphaProof paper (discussion)", November 2025 | read in part | M9 |
| ZulipDeBruijn2020 | Lean Zulip, "de Bruijn factor of Lean?", April 2020 | read in full | M5 |
| ZulipIMO2024 | Lean Zulip, "IMO results from Google DeepMind", July 2024 | read in part | M9 |
| ZulipPretty2022 | Lean Zulip, "Pretty proofs?", November 2022 | read in full | M4, M5 |
| Wave reports | Case study (F1, Proof C, Q-list); field E (E1, E4, E6, E7, E18–E20); field K (K1, K3); field B (B1, B2, B17); field H (AI16, AI17, AI26) | merged reports of this wave | throughout |

Also read, carrying no finding: Coqatoo (Bedford 2017, read in full: a proof of concept with no evaluation); Huang and Fiedler (1997, read in part: "basically accepted by the community", no evaluation); the DIALOG corpus paper (Benzmüller and others 2006, read in full: language style only); Edmonds and others (2022) and Paulson (2025) on de Bruijn factors of about 4 and 5.6 (read in part); Lamport (1993, read in part: readers' reactions to structured proofs "mixed"); Quaresma and Graziani (2023, read in part: syntactic readability proxies, no readers); Gießing and others (2026, read in part: linking Stacks tags to Mathlib); Hanna, Larvor and Yan (read in part: 3 students writing a proof in Lean); Bartzia, Boutry and Narboux (2024 slides, read in full: work in progress); Pelc (2014, read in part); Avigad (2010, read in part); Gowers (2013, blog post with poll results, read in part); the position paper of Yousefzadeh and Cao (2025, read in part). Known only from another source's account: Rav (1999), Azzouni (2004), Coscoy, Kahn and Théry (1995, search snippet), Wemmenhove and others (2026).

## 7. Objections and answers

### 7.1 How the attack was run

Five agents that had not written the draft each took a disjoint slice: A1 findings M1–M2; A2 M3, M7 and M10; A3 M4–M5 and the count's method; A4 M6, M8 and M9; A5 the summary and sections 3 to 8 against the brief. Each was given the report, the downloaded sources and the pinned Mathlib, not the writer's notes as conclusions, and had to raise an objection or record what it tried and could not break for every finding in its slice. A check in the workflow script then looked for slices whose labels were not covered; because A5 labelled its entries "S3 (case-study table)" rather than "S3", the check started two redundant re-runs (sections 3 and 5). The section-5 re-run completed (its entries, which it numbered A5-1 to A5-25, are called R5-1 to R5-25 here) and raised 25 further objections across the summary and sections 3 to 8; the section-3 re-run was lost when the container restarted and was not resumed, since section 3 drew 16 objections from A5 and R5. In all 121 objections were raised: A1 17, A2 18, A3 15, A4 21, A5 25, R5 25. Every finding drew at least three. Duplicates between A5 and R5 are answered together.

Verdicts: **accepted** (the body was corrected as stated), **partly accepted**, or **rejected** (with the reason).

### 7.2 M1 (generated proof prose)

| Objection | Raised | Answer |
|---|---|---|
| A1-1 | Hattori's four deviant outputs came from a one-pass summary, not from text without a summary. | Accepted: M1 now says "summarised in one pass instead of recursively". |
| A1-2 | The rule that errors gather where text is compressed is contradicted by Hattori's step-level errors and the statement slip; two cases cannot carry it. | Accepted: the localisation claim and the summary idea are removed; M1 now says errors appeared at each stage seen. |
| A1-3 | The summary's "unknown" fidelity rate for 2025–2026 models contradicts Hattori (2025) and LeanSide (2026). | Accepted: the unknown is narrowed to an independent rate on library statements and proofs. |
| A1-4 | FormL4's 10-sample check is a third judged case. | Accepted: added; "two" became "three, all small". |
| A1-5 | Herald is "one of the largest", not the largest; TheoremLlama's corpus is bigger; 44k or 45k. | Accepted (TheoremLlama labelled abstract only). |
| A1-6 | The 1999 and 2002 verdicts cover different proofs; the 2002 judge is not shown to be an outside reader. | Accepted: "outside reader" removed from M1 and from Q63; the different samples are stated. |
| A1-7 | 89.05% needs templates and the lemma library; without templates the loss is incomplete text, not errors. | Accepted: all four rows are now given. |
| A1-8 | The 1,242 steps come from 38 proofs, 21 of them lemmas; "easiest case" is unlabelled inference. | Accepted. |
| A1-9 | The report read three examples, not four; two of Hattori's are from Mathlib's Archive. | Accepted: "three published examples"; "Mathlib and its Archive". |
| A1-10 | Mathlib's lemma assumes a real seminormed space; the dropped r ≠ 0 matters only in a trivial space. | Accepted: both qualifications added. |
| A1-11 | H8 does not follow from M1. | Accepted: removed. |

### 7.3 M2 (generating the sentence from the formal statement)

| Objection | Raised | Answer |
|---|---|---|
| A1-12 | LeanSide gives a recent expert-judged rendering figure; the absence claim is too broad. | Accepted: LeanSide added (4 of 1,159 steps implicated the renderer, elementary statements); the absence is narrowed to library statements. |
| A1-13 | FormL4's 40 were from a filtered pool, so 0.575 is probably optimistic. | Accepted: the filtering and the likely bias are stated in M2, the summary and Q99. |
| A1-14 | "Success" is defined by the paper's earlier protocol; the summary's "faithful" contradicts the body's "undefined". | Accepted: one wording everywhere: success, defined elsewhere as semantic equivalence. |
| A1-15 | No source compares library with textbook statements. | Accepted: "a random sample of library statements was harder than the library's basic ones". |
| A1-16 | The Wu quotation is not in E19, and its caveats were dropped. | Accepted: cited to K1, with expert selection and competition level stated. |
| A1-17 | Bears-on line and label disagree; H11 is not argued. | Accepted: both now read Q99, P4, H10, P3. |
| A5-2, R5-9 | "Faithful" and "random Mathlib statements" misdescribe the check; M2 is also the error rate of option (b)'s back-translation; (c) presupposes Archē's cover-form statements. | Accepted: all three points are now in M2's Means and the Q99 row. |
| A5-14 | Same as R5-9 for option (b) and the cover form. | Accepted, as above. |

### 7.4 M3 (readers under a green check)

| Objection | Raised | Answer |
|---|---|---|
| A2-1 | Ayers points the other way: participants told the proof was Lean-checked were less confident in it. | Accepted: Ayers is now reported as pointing against over-trust. |
| A2-2 | "May add trust it has not earned" is unlabelled; LeanSide found confidence came from checking each step, not from the green mark. | Accepted: the §8.4 finding is quoted, the headline changed, the inference labelled. |
| A2-3 | No count stands behind "few read the formal text". | Accepted: replaced by what students said when asked to read it. |
| A2-4, A5-1, R5-19 | Showing back the claim and asking for confirmation was LeanSide's own design, and misreadings slipped through; per-step confirmation was considered and set aside as tedious. | Accepted: credited to LeanSide; the summary's Means and idea now say "necessary, not sufficient" and "proposed and set aside as tedious". |
| A2-5 | "Silently" is wrong; the 83% and the "three cases" count different units. | Accepted. |
| A2-6 | 21 of the 23 were undergraduates; the course had graduate students. | Accepted: population label corrected. |

### 7.5 M4 (what the library holds)

| Objection | Raised | Answer |
|---|---|---|
| A3-1 | The 1.1% is set by one- and two-line proofs; 54.6% of proofs of 40+ lines carry a comment (re-run of our script). | Accepted: we repeated the run and got the same figures; M4's heading, body and summary now report rates by length and drop "almost no explanation". |
| A3-2 | The proof-idea figures cover first module notes only and are lower bounds; all comments give 176 files, and a hand sample suggests about 3%. | Accepted: "about 1–3%, most likely near 3%"; after the check (7.17) the figures are called likely undercounts, not lower bounds, since a lexical count also has false matches. |
| A3-3 | The rating table was quoted selectively; readers also value cited lemmas and hidden trivia, which formal proofs supply. | Accepted: the full table and the author's conclusion are given; the heading now says readers value both. |
| A3-4 | Scholze did not formalise; Massot says formalisation's clarity can live in the finished library; the forum thread was a debate. | Accepted: all three corrected; confidence wording now "mostly consistent, with dissent". The narrow absence (no reader reports insight from a finished formal proof) held under the attacker's two searches. |
| A3-10, R5-22 | The style guide asks module notes to mention "proof techniques" and encourages comments in proofs; "mathematical meaning" is for definitions. | Accepted: the rules are now stated as written. |
| A3-11 | Kontorovich is not a maintainer, and he adds that Mathlib "serves as a resource for teaching". | Accepted. |
| A3-12 | Aberdein's point is non-entailment; the Klowden–Tao ellipsis changed its sense. | Accepted: both quoted in full. |
| A3-15 | Percentages were over 8,588 files with module notes, not 8,730; "Implementation notes or details" is 852; the hand sample excluded administrative comments. | Accepted: denominators, 852 and the filter are stated. |
| R5-5 | Avigad2023 and Massot2021 were labelled read in full though the deep read re-checked passages only. | Partly accepted: the sweep agent did read both whole (its notes say so); section 6 now gives both labels, and 1.4 says how such cases are shown. |

### 7.6 M5 (shape of library proofs)

| Objection | Raised | Answer |
|---|---|---|
| A3-5 | The ultrafilter proof is a human route (the case study's Proof C), Massot's is repackaging, and Aberdein speaks of derivations to axioms. | Accepted: the route bullet now says "a human route, not the one taught", Aberdein is removed from it, confidence on route is medium, and Means applies "where the library uses another route". |
| A3-6 | Shortness and lemma-splitting are design aims (maintainability, reuse), not "for the machine"; the median covers tactic proofs only. | Accepted: retitled "shaped for a large, reusable, checked library"; the reasons and the tactic-only qualifier are given. |
| A3-7 | Contributors disagreed on whether rewrites are more brittle; the simp rule aims at readability. | Accepted. |
| A3-8 | The focus-group sentence is the authors' conclusion about people writing proofs; the fastest bug-finder did not de-automate. | Accepted. |
| A3-9 | The `rw` gloss is our reading; 5.12 includes comments (3.42 without); compressed and mixed-unit figures were run together; the factor of 20 is partly prolix style. | Accepted: all four corrected. |
| A5-21 (Q102 row) | "Often another route" rests on two cases. | Accepted: "can take another route"; M5 says no count exists. |

### 7.7 M6 (step grain)

| Objection | Raised | Answer |
|---|---|---|
| A4-1, A5-8, R5-4 | "One to three" describes students' own steps, not what tutors accepted; a tutor rated a single step "too small". | Accepted: heading, body, summary and Q13 now separate students' steps from tutors' judgements. The attacker's figure of about 30 of 135 steps rejected by the one mathematician was not found in the passages we read, so it is not reported. |
| A4-2 | The "insufficient" quotation is from the 20-step LPAR 2006 study, not the 47-step one. | Accepted: own bullet and source row. |
| A4-3, A5-23, R5-6 | Four keys in labels had no source row; Gowers2013poll's row did not match. | Accepted: rows added for the three Schiller papers, LPAR 2006 and Tao2024MAP; the poll moved to "also read". |
| A4-4 | Counting named lemmas in a Mathlib proof is not the DIALOG unit; unlabelled inference. | Accepted: labelled, and restricted to Archē's own step-aligned proofs. |
| A4-5 | The 47 steps were not "selected for complaints"; "not previously used"; the rules are not a starting rule. | Accepted. |
| A4-6 | The raters were students and post-docs; the quoted words are the author's paraphrases. | Accepted. |
| A4-7 | The Nuprl proofs came from a library built for readability. | Accepted. |
| A4-8 | 2.76 is our count; the users were intermediate and expert; contexts are their own proof search. | Accepted. |
| A4-9 | H17 and Q158 are listed but not argued. | Accepted: removed from M6. |
| A4-10 | The summary drops the split confidence. | Accepted. |
| A4-11 | "Never tested" rests on one paper per line. | Accepted: "report no test with readers in the papers read". |

### 7.8 M7 (displays)

| Objection | Raised | Answer |
|---|---|---|
| A2-7 | Explorable Proofs tested worked examples and links, not expand-on-demand; Alrabbaa tested expand-on-demand and found nothing. | Accepted: heading, body, summary and Q158 now name the tested form; Alrabbaa is described as the expand test. |
| A2-8 | B2 found on-demand commentary harmed retention; "safest default" is unsupported. | Accepted: B2 cited; "candidate default, untested beyond the hour". |
| A2-9 | The velocity quote was selective; novelty, concision and the chatbot baseline are confounds. | Accepted: all named, with the authors' own reply. |
| A2-10 | Not all four proofs were checked by hand. | Accepted. |
| A2-11 | Aitken's quote was cut; the context is experts building a proof. | Accepted. |
| A2-12 | Shi's line is the authors' synthesis about people writing proofs. | Accepted. |
| A2-13 | The four witnesses trace mostly to Massot, who limits step detail to elementary mathematics. | Accepted: both points added. |
| A2-14 | Tao2024MAP lacked a row; detail on demand was considered before (Q158 c, d). | Accepted: row added; the idea is reworded to the computed aids. |
| R5-20 | "Detail on demand helped" omits the chatbot comparator and the null ordering result. | Accepted. |
| R5-15 | The H14/H15 row's "not tested" reads against M7. | Accepted: H15 now says background on demand (prerequisites opened in place) is untested, distinct from M7's in-proof aids. |

### 7.9 M8 (techniques)

| Objection | Raised | Answer |
|---|---|---|
| A4-12, R5-18 | "Cannot" asserts impossibility; AI16's 69.7% agreement of a lemma-use signal on route is a measured near-case. | Accepted: retitled; the figure is reported as a measure of route, not technique. |
| A4-13, R5-24 | The searches were by one agent of this session, not two. | Accepted: M8 and 8.2 now say who searched. |
| A4-14 | The tactic-only quote describes the earlier version; the 2014 paper adds term-level features. | Accepted. |
| A4-15 | The row is the `induct` method; 59.1% is of training data points. | Accepted. |

### 7.10 M9 (machine-found proofs)

| Objection | Raised | Answer |
|---|---|---|
| A4-16, A5-9 | Krympa, `calcify`, Proof-Refactor and Sledgehammer make proofs more readable automatically. | Accepted: retitled "partly human and partly tool work"; tools listed, Sledgehammer as a snippet-only lead. |
| A4-17 | Chen called AlphaGeometry's output human-readable; it is not a proof assistant. | Accepted: both added; confidence lowered to low to medium. |
| A4-18, A5-4, R5-3 | M5 shows human-written formal proofs are also hard to read, so the evidence is about formal output, not provenance; "holds for correctness" is disputed (AI17). | Accepted: the H8 verdict is now "Sharpened", and cites AI17. |
| A4-19 | The quotation is from Ilin alone; Fu is a refactoring tool. | Accepted. |
| A4-20 | ETP says "possible", not "thinks". | Accepted. |
| A4-21 | "Poorer" has no comparison. | Accepted: "hard to read, as library proofs often are". |

### 7.11 M10 (evidence about learners)

| Objection | Raised | Answer |
|---|---|---|
| A2-15 | The survey's "no systematic comparative study" is about comparing proof assistants. | Accepted: replaced by "still at its debut". |
| A2-16 | The list omits the Saarland and Coq populations and two unread possible exceptions; iGeoTutor is not a proof assistant. | Accepted: "among the sources read"; all added. |
| A2-17 | The literature supplies one delayed warning (B2), so "not by the literature" is too strong. | Accepted. |
| A2-18 | The absence grade rests on searches not recorded for M10. | Accepted: 8.2 now lists the queries behind M10. |

### 7.12 The summary

| Objection | Raised | Answer |
|---|---|---|
| A5-3 | Items 5 to 9 had no "Means", and M10 had no item. | Accepted: all added; the summary stays within one page. |
| A5-10 | Idea 4 dropped its caveat and misread Hattori. | Accepted: idea removed (see A1-2). |
| A5-11, R5-21 | "Under 1.3%" is not a bound. | Accepted: "roughly 1–3%". |
| A5-12 | Item 5's single "high" hides medium on route and automation; the median is for tactic proofs. | Accepted. |
| A5-13, R5-16 | "Attacked every finding" was untrue at the draft. | Accepted: it is true now, with the count. |
| R5-17 | "Few were checked" should be "none outside the makers' circle"; "where someone looked" was our own reading. | Accepted. |
| A3-14 | Bears-on lists disagreed between summary, body, labels and section 4. | Accepted: section 4 was rebuilt from the findings' bears-on lines. |

### 7.13 Section 3 (the case study's questions)

| Objection | Raised | Answer |
|---|---|---|
| A5-15 | Mathlib's `Counterexamples` folder is a precedent for Q62's option (b). | Accepted: we confirmed 31 files at the pin; Q62 is now "in part (precedent only)". |
| A5-16, R5-10 | Q63's "outside reader" misreads M1; M1 concerns proof prose, not heuristics; the leaning has no letter and ignores (c)'s cost. | Accepted. |
| A5-17, R5-7 | Q13's leaning (b) contradicts M6's grain-follows-profile. | Accepted: the tension is stated and the row left undecided, with a reconciling option. |
| A5-18, R5-11 | Nothing in M7 tests a head summary or outline; "detail on demand" is (c) or (d). | Accepted: the row now says the field gives no evidence between the layouts. |
| A5-19, R5-8 | Q101 should say (d) fared badly when claims were mapped by a model, and fit (d) only for Archē's own reviewed proof prose. | Accepted: combined into the new leaning. |
| A5-20, R5-12 | Q124 misreads Herald, cross-refers wrongly, and "cheapest" has no source. | Accepted. |
| A5-21 | Q102's "often another route" rests on two cases. | Accepted (see 7.6). |
| A5-22 | Q25's leaning is by elimination; AI16 bears on (a)'s cost. | Accepted. |
| R5-13 | Q102 also asks for which proofs alignment is worth its cost; automation is (b)'s stated risk. | Accepted: both said. |

### 7.14 Section 4 (the hypotheses)

| Objection | Raised | Answer |
|---|---|---|
| A5-5, R5-1 | P4 "Against as written" is too strong; P4 does not say prose reaches "machine-checked". | Accepted: "Sharpened". |
| A5-6, R5-2 | H20 "Against" rests on an absence; K3 holds the argued case. | Accepted: "no support from formal checking (absence)", with K3 cited for the argument. |
| A5-7, R5-14 | The table did not match the findings' bears-on lines (H17 contradiction; missing findings); M3's live checker sits against P3. | Accepted: rebuilt; H17 removed from M6; P3's tension recorded. |
| A3-13 | Formal proofs show H6's packaging explicitly (contradiction and contraposition are tactics). | Accepted: H6 now says the packaging is explicit and the idea absent. We did not repeat the attacker's tactic counts, so they are not quoted. |
| A4-9 | H17 contradiction (same as A5-7). | Accepted. |

### 7.15 Sections 5, 6 and 8

| Objection | Raised | Answer |
|---|---|---|
| A5-24 | Sledgehammer, `#explode`, LeanAide, unevaluated displays and Hentschel 2016 were neither covered nor listed. | Accepted: all listed in section 5. |
| R5-23 | Zammit's thesis and a TUM Isar thesis are leads on Isar and Mizar readability; the failed Lean perceptions paper belongs in "could not be read". | Accepted. |
| A2-14, A4-3, A5-23, R5-6 | Missing source rows. | Accepted (see 7.7). |
| A5-25, R5-25 | The report names no model; 8.4 and section 7 were empty; terms were undefined. | Partly accepted. Section 7 and 8.4 are filled, the STATE block goes in the final commit, and tactic, term mode, docstring, kappa and ultrafilter are defined in 1.1. The model is described as the one the brief names for all report sessions, with no fallback; it is not named by identifier, because this session's operating rules forbid writing model identifiers into files pushed to the repository, and the brief already records it. |

### 7.16 What the attackers tried and could not break

Among the entries recorded as held: the option letters of all ten rows of section 3 against the case study; the summary's length against the merged reports; the figures 0.575, 0.875, kappa 0.373 and the case study's theorem against their sources; eight "read in full" labels against the extracted texts; the search counts in 8.2 against the agents' notes; the plain declaration counts on the pinned Mathlib (193,275 by grep); the narrow absence that no reader reports insight from a finished formal proof; and, with fresh searches, the absences of a human-rated informalisation figure for 2025–2026 models on library statements, of a validated technique label read off formal proofs, and of any evaluation of the Natural Number Game.

### 7.17 The check of the corrections

A further agent (V1) checked all 121 answers against the body. It found ten corrections not fully carried into the summary or tables (the M9 summary item lacked a Means; 8.4 was empty; the summary's grade and Means for M5, the ordering result for M7, the scope of M10, the bias of the 0.575 figure, the rates by length for M4, and the hypothesis line did not yet match their findings; the P6 row cited M5, whose bears-on line lacked P6) and ten new slips: Q101's leaning allowed option (d) while P4, H10 and M1 said "formal object only"; TheoremLlama's corpus size came from its §2.1, not the abstract (we then read §2.1); "sections 3" for "section 3"; seven attacking agents where six produced objections; the Lurch experiments missing from the could-not-be-read list; a left-out item contradicting M9; two labels missing P5 and Q95; proof-idea figures called lower bounds though a lexical count also has false matches; and M1's "outside its makers' circle", which the FormL4 check does not fit. All twenty were fixed as the agent proposed, except that P4 and H10 were qualified rather than dropping (d) from Q101, and M1's wording was then corrected once more (the 2002 expert was not an author and judged 20 texts): M1 now says every fidelity judgement found was small and run by a study with a stake in the result. The summary states the H8 point and M10's two possible exceptions more briefly than the body.

## 8. How the report was made

### 8.1 The run

The session started at 23:29 UTC on 30 November 2026 from `research/wave-1` and worked on `research/formal-to-informal`. It used the Workflow tool (multi-agent mode was on). Every agent and the main session ran on the model the brief names for all report sessions; every agent message in the four workflow transcripts was served by that model, the session's own record shows the main session served by it too, and there was no fallback.

| Stage | Agents | Workflow run | What each did |
|---|---|---|---|
| Sweep | S1 early proof-to-text systems, step size and the de Bruijn factor; S2 informalisation by language models and machine-found proofs; S3 people reading displays derived from formal systems; S4 testimony, Mathlib's own rules, techniques from formal proofs | wf_c0a72347-feb | Searched, downloaded and read sources; wrote notes with verbatim quotes, reading labels and grades |
| Deep read | D1 the Cambridge rating study and early generators; D2 informalisation and Explorable Proofs; D3 LeanSide, display studies and step grain; D4 a count on the pinned Mathlib and the testimony | wf_aac1b2ec-4ef | Re-opened each source, checked every quote and figure against the text, and recorded corrections to the sweep notes |
| Attack | A1 M1–M2; A2 M3, M7, M10; A3 M4–M5 and the count; A4 M6, M8, M9; A5 the summary and sections 3–8; R5 a redundant re-run on sections 3–8; a second re-run (section 3) lost to a container restart | wf_2d687253-2b9 | Re-opened the sources and the pinned Mathlib and tried to refute their slice (section 7) |
| Check | V1: does each correction marked as made appear in the body? | wf_d88a8645-90b | Checked all 121 answers; found 10 not fully applied and 10 new slips, all then fixed (7.17) |

The writer (the main session) folded the notes into findings, wrote every section, and answered the objections. Where the deep read corrected the sweep, the corrected figure is used.

### 8.2 Searches, fetches and refusals

The agents ran 74 web searches in standard mode (the main session ran one more, a test before the sweep): sweep 52 (S1 13, S2 12, S3 14, S4 13), deep read 6 (D2 3, D3 3), attack 16 (A1 3, A2 3, A3 2, A4 3, A5 2, R5 3); the lost re-run's searches are unknown. None was refused or returned an error. The absences claimed rest on these:
- M2 (no independent 2025–2026 rate on library statements): S2's queries 2, 9 and 12; D2's three; A1's two; R5's two.
- M4 (no reader reports insight from a finished formal proof): A3's two.
- M8 (no validated technique labels from formal proofs): S4's queries 3 and 4; A4's three; field H's AI16.
- M10 (no delayed learning; no long-term adults; no Natural Number Game evaluation): S3's queries 2, 4, 5, 12, 13 and 14; A2's three.

Failed downloads: the eye-tracking study of formal proofs (connection reset twice); a students'-perceptions paper on Lean (error page); two Lurch papers (HTML pages); the first copy of the Shi, Pierce and Head pilot (a 404; a second copy was found); the Huang 1994 dissertation (an empty file).

### 8.3 Our own counts

On Mathlib at the pinned commit 6ebcce37 (22 November 2026), 8,730 files under `Mathlib/`: a comment lexer found `--` line comments, nested `/- -/` blocks, `/--` docstrings and `/-!` module notes, skipping strings. Declarations: column-0 `theorem` or `lemma`, with attributes and modifiers allowed (193,345; a plain grep gives 193,275; 56 indented ones are missed). A proof body runs from the first `:=` at bracket depth 0 (or a `|` or `where` line) to the first blank line or column-0 line; its length is the number of lines it spans. A proof "has a comment" if a `--` or non-doc `/-` comment starts inside it (2,198); a line-based cross-check gave 2,213 of 193,496. Rates by body length (1.7% at 6–9 lines up to 54.6% at 40 or more) come from an attacker's re-run of the same script with finer bins, which we repeated with the same result. Of the 1,979 commented proofs left after removing those whose comments are all administrative (porting notes, to-do notes, deprecations), 60 were hand-sorted: 42 explain a mathematical step or plan, 18 are about Lean. Docstrings: a `/--` comment immediately before the declaration, skipping attributes (29,579). Module notes: the first `/-!` block per file (8,588 files have one), matched against a narrow proof-idea pattern (`## (Main )?[Pp]roof|[Pp]roof (sketch|outline|strategy|idea)|[Ii]dea of (the )?proof`; 30 files, about 24 genuine on a hand check) and a broader phrase set (110 files, not hand-checked); over all comments the broad set matches 176 files, and the attacker's hand sample of 25 further files matched by looser phrases found 11 that state a proof's plan. All figures are lexical approximations, not Lean's parse; the proof-idea figures are likely undercounts, since the patterns miss other wordings, though the broad set was not checked for false matches. The `Counterexamples` folder holds 31 files.

### 8.4 Cost record

- **Agent runs:** 16 through the Workflow tool: 4 sweep, 4 deep read, 7 attack (5 planned, 2 redundant re-runs started by a labelling mismatch, one of them lost to a container restart), 1 check. At most 5 ran at once (the attack); search-heavy agents at most 4 at once (the sweep).
- **Subagent tokens:** about 1.37 million output tokens counted from the transcripts (sweep 0.41 million, deep read 0.33 million, attack 0.55 million, check 0.08 million). The Workflow tool's own totals were 1.07 million for the sweep, 0.86 million for the deep read and 0.22 million for the check; its total for the attack was lost in the restart.
- **Elapsed:** about 2 hours (23:29 UTC on 30 November to about 01:30 UTC on 1 December 2026), including one container restart during the attack; no completed work was lost.
- **Models:** every agent and the main session ran on the model the brief names for all report sessions; every agent message in the four workflow transcripts was served by it; no fallback.
- **Searches:** 74 web searches in standard mode, none refused or failed; the lost re-run's searches are unknown.
- **Failed agents:** none failed on its own; one redundant re-run was lost to the restart and not resumed.
- **Workflow tool:** worked; no launch stalled for approval. Runs: wf_c0a72347-feb (sweep), wf_aac1b2ec-4ef (deep read), wf_2d687253-2b9 (attack), wf_d88a8645-90b (check).
