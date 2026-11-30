<!-- STATE
Second session, started 2026-11-30 18:28 UTC on claude-opus-5-5 (the first, on claude-fable-5-2, ran about 35 minutes from about 17:50 UTC and was stopped at the owner's direction; its sweep, run wf_c6cfee81-427, was lost with its scratch folder and is not resumable).
Done: reading; sweep and deep read of batch 1 (S1-S4, run wf_969edf16-f89, 8 agents, all returned); findings F1-F9 drafted from it below.
Running: batch 2 (S5, S6, S8; run wf_c9607685-595, started 19:45 UTC). Its notes are in scratch only; if this session dies before they are folded in, rerun batch 2 with the same script and args.
Next: fold batch 2 in as F10-F12; write the summary, section 2 table, section 4 (what each level allows), the questions table, sources; push the draft; then the attack (about five agents), corrections, final.
-->

# Judging written proofs report

Ticket #12, a design question of the first research wave. Draft in progress.

## 1. How to read this report

### 1.1 What it answers

The question is: how can a proof that a learner writes out be judged reliably, and what does the answer allow Archē to build? "Judged" means that something decides whether the proof is correct and complete, and says where it fails. The vision statement hopes for more (H20): that the system also recognises the proof's techniques and shows other approaches. This report covers all three, but most of the evidence is about the first.

### 1.2 Labels

- **H1 to H27** are the hypotheses of the vision statement, by its numbers.
- **P1 to P9** are its nine proposals not yet ruled on, numbered in its order as the first case study numbers them: P1 no points, streaks or leaderboards, and nothing compares learners; P2 after the entrance examination the profile is drawn only from ordinary work; P3 AI is spent when a unit is made, not each time a learner acts, so an ordinary sitting needs no live AI; P4 three visible content states; P5 one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours stay out of the daily view; P8 alternative formalised proofs live in Archē's own Lean project; P9 gaps on learners' routes set the build order.
- **Q01 to Q165** are the questions of the first case study (`case-study-finite-products-compact.md`, section 5).
- **F1, F2, …** are this report's findings.

### 1.3 Grading

After each finding a label in square brackets gives:

- **the kind of evidence:** controlled study (something was manipulated and compared), observation (something was measured or described, nothing manipulated), expert testimony, or our own inference;
- **who was studied:** school pupils, undergraduates, mathematicians, or "other:" followed by the exact population. Much of the evidence here is about machines, not people: "other: language models judging machine-written competition proofs", for example;
- **the hypotheses and proposals** it bears on;
- **the sources**, by the keys of section 8.

Section 8 says how each source was read, with one of five labels: *read in full* (downloaded and the extracted text read throughout), *read in part* (downloaded and extracted, some sections read; the sections are named), *abstract only*, *search snippet only*, and *known only from another source's account*. A page seen only through a tool that returns a model's summary of it counts as the last.

### 1.4 Words used

- **False pass:** the judge accepts a proof that is flawed. **False fail:** the judge rejects a proof that is correct. A judge's **false-pass rate** is the share of flawed proofs it accepts; its **false-fail rate** is the share of correct proofs it rejects. These two numbers are what matters. **Agreement** between two judges is not accuracy: two judges can agree and both be wrong.
- **Base rate:** the share of flawed proofs in a test set. A judge that rejects everything scores high on a set where most proofs are flawed.
- **Language model**, or model: a large language model such as GPT-5, Claude or Gemini, used here as a judge of proofs.
- **Reference proof:** a correct proof of the same statement given to the judge. **Marking scheme:** a list of the steps a proof must contain, with points, written before judging.
- **Comparative judgement:** judges see two pieces of work side by side and say which is better; many such choices are turned into a rank order.
- **Formal proof:** a proof written in the language of a proof assistant, a program (Lean, Rocq, Isabelle) that checks every step mechanically. **Autoformalisation:** the machine translation of a proof in ordinary language into a formal proof.
- **Live judge:** a judge that runs while the learner waits, on the learner's own text, which P3 keeps out of an ordinary sitting.

## 2. The ways of judging a written proof

*To be completed with batch 2.*

## 3. Findings

### F1. No judge of written proofs has a measured false-pass rate on proofs that learners wrote at Archē's level

**Found.** Every number this report could find for how often a judge accepts a flawed proof was measured on something other than proofs written by learners of second-year university mathematics and above.

- Benchmarks of language-model judges use proofs written by other models, mostly for competition problems (QEDBench, the Open Proof Corpus, ProofBench, Hard2Verify, TROJAN, IMO-GradingBench) or for research problems (Sun; the Pseudo-Formalization study). Their labels come from experts, which makes them the best measurements there are, but the proofs are not learners' proofs.
- The studies that judged proofs written by real students give agreement with human graders, never false-pass and false-fail rates with a base rate. They cover induction proofs in one discrete-mathematics course (Zhao and colleagues, 2024 and 2025), one five-part problem in one proof-based computing course with 30 scripts (Mahinpei and colleagues), 100 answers to proof questions on one linear-algebra examination (Yue and Klein, a technical report), and high-school examination work with some proof parts (Mao and colleagues).
- For human graders the only check against a key is one study of eight mathematicians and eight arguments (Weber 2008).

So nobody can say today how often any judge, human or machine, would pass a flawed proof that an Archē learner wrote of, for example, the tube lemma. That number would have to be measured on Archē's own proofs.

**Evidence.** [observation; other: language models judging machine-written proofs; undergraduates; mathematicians; H20, H22; S3, S4 sources: QEDBench2026, OPC2025, ProofBench2025, Hard2Verify2025, TROJAN2026, IMOBench2025, Sun2026, PseudoFormal2026, Zhao2024, Zhao2025, Mahinpei2026, Yue2025, Mao2026, Weber2008]

**Bears on.** H20 (the system checks a proof), H22 (stated confidence), P3. It does not refute H20; it says H20's first clause is untested on Archē's material.

**Means for Archē.** Before any machine verdict on a learner's proof is written to the profile, Archē must measure the judge on its own proofs: a set of learners' (or realistic) proofs of its own units, some correct and some flawed, labelled by at least two mathematicians under written rules (F6). Q160's option (c) is not one option among four; it is a precondition of the others.

**Confidence.** High that the measurement is missing from what was found. Medium that it does not exist: searches were bounded (section 9) and work in 2026 moves fast.

### F2. On whole proofs, language-model judges have passed between a sixth and three quarters of flawed proofs, and which way they err depends on the setting

**Found.**

- *University level, model-written proofs.* On more than 1,300 upper-undergraduate and early-graduate proofs, seven judges of early 2026 passed 38% to 75% of the proofs that experts failed, and failed 2.5% to 12.3% of those experts passed. The best (GPT-5.2 Pro) passed 38.0% and failed 8.8%. About a third of the proofs were flawed (experts passed 67.7%). "Pass" was a score of at least 0.9 on a tiered rubric whose 0.9 tier admits some hand-waving. The judges were lenient in discrete fields and harsh in complex analysis (QEDBench).
- *Olympiad level, model-written proofs.* On a set where 64% of proofs were flawed, the best 2025 judge (GPT-5) was right 89.3% of the time, about the 90.4% agreement between human experts; false passes and false fails were not given separately (Open Proof Corpus). With a step-by-step protocol, GPT-5 passed about 6% of flawed responses and failed about 14% of correct ones, so it erred strict; weaker verifiers passed nearly everything (Hard2Verify; the base rate of 79% flawed is our inference from the reported rates' denominators). Without reference or guidance, 2025 models put single proofs in the right one of four grade bands 44% to 54% of the time, while agreeing with humans at r = 0.93 to 0.96 on each prover's average grade (IMO-GradingBench).
- *Research level.* On 21 proofs, GPT-5.4 passed on average 2.3 of 10 invalid proofs and rejected 2.7 of 11 valid ones (Sun). On 100 arXiv papers with errors their authors later corrected, a small model missed about 40% of the errors (Pseudo-Formalization).
- *Real students' proofs.* An o3-mini judge, given the rubric and the instructor's solution, agreed with teaching assistants on 67% of rubric items where the assistants agreed with each other on 87%, and on 33% for the last, dependent part. Where it disagreed it was usually stricter: it demanded steps the course lets students skip and sometimes marked down routes that differed from the instructor's (Mahinpei; 30 scripts; the direction is described, not counted). On high-school examination work, judges matched an expert's score exactly at most 38% of the time against 82% between two humans, and in Gemini 3 Pro's 64 large disagreements they were mostly too lenient (Mao).

The published numbers therefore run from strict to very lenient. They are not comparable with each other: the proofs, fields, pass marks, prompts and judges all differ. QEDBench's 38% and Hard2Verify's 6% should not be averaged.

**Evidence.** [observation; other: language models judging machine-written university, olympiad and research proofs; undergraduates (Mahinpei, 30 scripts); school pupils (Mao); H20, H22, P3; QEDBench2026, OPC2025, Hard2Verify2025, IMOBench2025, Sun2026, PseudoFormal2026, Mahinpei2026, Mao2026]

**Bears on.** H20; Q160 (which way a judge errs). Goes against an unqualified H20: on the only university-level benchmark with false-pass rates, no judge passed fewer than about a third of flawed proofs.

**Means for Archē.** A judge's direction of error is a property of the whole setting (judge, prompt, pass mark, field, kind of proof), not of the model, so it must be measured in the setting Archē would use. A false pass is the worse error for Archē, because the aim is understanding itself and a passed flawed proof tells the learner and the profile something false; a false fail is visible to the learner and can be argued with (our inference; see F5 and section 4).

**Confidence.** High for the figures as reported. Medium for what they imply about learners' proofs (F1).

### F3. The failures that matter most for a learner's proof are the ones judges are known to commit, but none has a measured rate

**Found.** The first case study feared three patterns in a learner's proof: every sentence true but one inference invalid; a step that says "by the usual argument" without carrying it out (Q28); and a valid proof of a narrower claim than the one asked (Q89). The sources show judges committing each, in examples the authors chose:

- Judges stated a fatal flaw in their own critique and still gave a passing or generous score (QEDBench, appendix F.3).
- Judges silently repaired gaps: instead of flagging a missing justification they supplied the argument themselves, or restated the flawed reasoning and approved it; the authors call this "prevalent across all models" (Naik and colleagues, 2026).
- In a small 2026 audit (abstract only), two frontier graders required to pass a proof accepted 13 of 16 texts edited to contain either a fatal error or an argument replaced by an announced omission, sometimes while quoting the edited passage (Verification Gap).
- A judge that saw a construction fail for some cases still gave it half credit; a valid proof of an unrelated theorem got a quarter; "proofs" of a false statement got 0.9 from nearly every judge (QEDBench, appendix N). A mid-size verifier accepted a claim proved at a single point and a case analysis missing a branch (Hard2Verify).
- As writers, models call essential steps "trivial" (Petrov and colleagues), so a judge trained on model writing may treat the same move as normal.

No source measures how often any one of these happens. Part of it is a choice of standard, not an error: some benchmarks deliberately pass routine omissions (QEDBench's 0.9 tier; TCS-Bench's verifier is told to tolerate "the rest follows by simple algebra"), which is exactly the question of rigour that Q116 asks Archē to rule on.

**Evidence.** [observation and controlled study (Naik, TROJAN manipulate prompts or inputs); other: language models judging machine-written and machine-edited proofs; H20, H22; QEDBench2026, Naik2026, VerificationGap2026 (abstract only), Hard2Verify2025, PetrovUSAMO2025, TCSBench2026]

**Bears on.** H20; Q28, Q89, Q95, Q116.

**Means for Archē.** A test set for any judge must contain these three patterns on purpose, at known rates, on Archē's own statements. Whether "by the usual argument" is acceptable must be ruled before a judge is measured, since the same text is a pass under one standard and a fail under another.

**Confidence.** Medium that the patterns are real and common enough to matter (many authors report them independently). Low on how common.

### F4. Preparing the judge when the unit is made helps the strongest judges a great deal, but each learner's proof still needs a live call

**Found.**

- On olympiad proofs scored 0 to 7, 2025 judges with no reference and no marking scheme over-scored by 0.9 to 2.6 points on average. Given a reference proof and an expert-approved marking scheme, the strongest (o3, GPT-5) came close to no bias (−0.01 and +0.30), while others still over-scored by 0.6 to 1.8. Most of the gain came from the marking scheme. A scheme regenerated by another model made judges worse (ProofBench). The experts graded with the same scheme the judges saw, which favours agreement.
- On 48 olympiad proofs into which the authors had injected errors, three small judges did better without the scheme than with it; in cases the authors picked, they matched the scheme's surface and gave full marks to proofs experts scored 0 or 1 (TROJAN). Averaged over all models, the scheme still helped.
- Giving the judge the official solution changed accuracy by −2.7 to +4.7 points, which the authors call small and not significant (Open Proof Corpus).
- On real students' proofs, a judge given the instructor's solution sometimes marked down different routes even though its prompt said they need not match (Mahinpei, qualitative). A team building a feedback tool for first-year proof exercises recommends precomputing reference solutions and marking schemes, with the course's conventions, to cut spurious objections and live cost (Gohr and colleagues; expert testimony of the builders).
- A grader that picks the closest stored reference proof, splits it into key steps and builds a rubric from it improved partial credit over a single pass, and the reference analysis can be cached in advance (RefGrader); how accurately it picks the reference was not measured.

**Evidence.** [controlled study (ProofBench, TROJAN, RefGrader manipulate what the judge sees); observation; expert testimony (Gohr); other: language models judging machine-written olympiad proofs; undergraduates (Mahinpei); H20, P3, H25, H10; ProofBench2025, TROJAN2026, OPC2025, Mahinpei2026, Gohr2026, RefGrader2025]

**Bears on.** P3, H20, H25; Q93, Q97, Q165.

**Means for Archē.** P3 can be half kept: a reference proof, a marking scheme and a list of acceptable omissions can be written when a unit is made, once per proof in the library, and reviewed. But the judgement of each new text a learner types is a call to a model at that moment. So H20 for free prose and P3 as written cannot both hold. H25 already allows it at cost. One judged proof cost, in 2025 and 2026 list prices, from about $0.02 (a small model on an olympiad proof) to about $1 (structured verification of a research paper); in 2025, about $0.01 to $0.40 per olympiad proof for frontier judges (our division of reported totals). Section 4 sets out the choices.

**Confidence.** High that a scheme helps strong judges on olympiad proofs. Medium that it transfers to learners' proofs, where a learner's route may differ from the stored one (F9).

### F5. No judge has been shown to know when it is wrong, and asking the same judge again does not help

**Found.**

- No study was found that measures whether a proof judge's stated confidence matches how often it is right against human labels.
- Asking one judge several times and taking the majority gives small or no gains: on 48 olympiad proofs, 16 samples from one strong judge agreed with each other on 38 proofs while its over-scoring stayed at +1.4 points (TROJAN); averaging five runs of o3 lowered error slightly (ProofBench); sampling and averaging gave no consistent gain (RefGrader). Agreement between runs of one judge is therefore not a sign that the verdict is right. In a research-level benchmark, 93.4% of one model's acceptances of its own proofs were unanimous across its samples (TCS-Bench).
- Disagreement between *different* judges, or between prompts built to disagree, does carry signal: critiques from other models separated correct from incorrect research proofs with an area under the curve of 0.85 to 0.90 (where 0.5 is chance and 1 perfect), but measured against an automated grader, not humans (TCS-Bench); eight prompts that each assume a different grade cut one judge's over-scoring from +1.4 to +0.3 points (TROJAN).
- Outside proofs, routing uncertain items to people worked only by routing many: on a first-year calculus examination, filtering GPT-5's grades by confidence reached near-human fit only by leaving about 70% of items to humans (Kortemeyer and colleagues; not proofs).
- Human experts flagged fewer than 3% of olympiad proofs as uncertain (Open Proof Corpus).
- A machine grade shown to human graders anchored them: it narrowed their typical disagreement without changing its average size (Vanhoyweghen and colleagues; short exercises, not proofs).

**Evidence.** [controlled study and observation; other: language models judging machine-written olympiad and research proofs; undergraduates (Kortemeyer, Vanhoyweghen; not proofs); H20, H22; TROJAN2026, ProofBench2025, RefGrader2025, TCSBench2026, Kortemeyer2025, OPC2025, Vanhoyweghen2026]

**Bears on.** Q94 (blocking): what the system does when it cannot trust its judgement, and how it knows. H22: "stated confidence" of a judged proof has nothing to be calibrated against yet.

**Means for Archē.** Option (b) of Q94, two independent passes with "unjudged" when they differ, is supported only if the passes are truly different (different models or adversarial prompts), and how often their disagreement catches an error is not measured on proofs. An "unjudged" state must exist, and a person may need to see what falls into it.

**Confidence.** Medium. The negative results on self-consistency are consistent across four sources; the positive signal from diversity is measured against machines, not mathematicians.

### F6. Human experts are the only reference there is, and they disagree mainly about standards, not about what they see

**Found.**

- Against the author's key, eight mathematicians judging eight arguments accepted 2 of 31 definite verdicts on flawed arguments and rejected 1 of 16 on valid ones (our count from the paper's table). Both acceptances fell on a "gap" argument whose missing step all eight noticed; whether it was valid depended on whether the theorem filling the gap counted as known (Weber 2008).
- 109 mathematicians split 29 to 80 on one contested calculus proof, chosen because it had split a smaller panel. Applied mathematicians accepted it more often. When shown a specific objection, 1 of the 29 who had accepted changed their mind, so they differed in standard, not in noticing (Inglis and colleagues 2013). On typical proofs, nearly 100 mathematicians agreed above 98% (Weber and Czocher 2019, known only from another source's account).
- Four professors scoring the same seven student proofs out of 10 differed by 3 or more points on five of them, mostly through one severe grader. Some slips were missed by one or two of the four (Moore 2016).
- Mathematicians say they ask more justification of students than of colleagues (6 of 8 in Weber 2008), and their standards move with the course's level and goals and with the kind of assessment (Davies and colleagues 2023). Referees of research papers do not check every step, and say mistakes hide mainly in the gaps authors treat as obvious (Greiffenhagen 2024, from interviews with editors).
- Under written rules for acceptable omissions, with reference solutions and double grading, 13 expert judges agreed on correct or incorrect for 90.4% of the olympiad proofs graded twice, and the authors say most disagreements came from one judge overlooking an error (Open Proof Corpus). Teaching assistants in one course agreed on 87% of rubric items, and their disagreements usually arose when one missed an error (Mahinpei).
- Expert time is large: minutes per elementary argument when thinking aloud, and most mathematicians reached only two of four journal-level arguments in 45 minutes (Weber 2008); a research paper takes a referee about 8 to 10 hours (Greiffenhagen). Comparative judgement by mathematicians took about 11 to 22 seconds per pair, but only on texts of 40 words or fewer, and its rank orders correlated weakly (r = 0.23 to 0.28) with other measures of proof comprehension (Davies and colleagues 2020, 2021).

**Evidence.** [observation; mathematicians; other: expert judges of machine-written competition proofs; other: teaching assistants; expert testimony (editors); H20, H10, H22; Weber2008, Inglis2013, WeberCzocher2019 (second hand), Moore2016, Davies2023, Greiffenhagen2024, OPC2025, Mahinpei2026, Davies2020, DaviesAJ2021]

**Bears on.** Q116 (who sets the standard of rigour), Q108 (an outside criterion for the profile), Q93, Q160; H10 (what "reviewed" means).

**Means for Archē.** A label of "correct" on a learner's proof means "correct under a stated standard". The standard must be written down (what may be omitted, what may be cited, what counts as known at this point of the library), as the Open Proof Corpus did, before any judge, human or machine, can be measured. Measuring a judge needs at least two experts per proof, and their agreement with each other is the ceiling. A single mathematician examining a learner is a noisy criterion for Q108.

**Confidence.** High that standards vary and that written rules raise agreement. Medium on the size of human error rates: only one small study has a key.

### F7. Learners judge proofs poorly, their own included, so self-comparison cannot carry the profile

**Found.**

- Beginning undergraduates in one study judged clearly flawed short proofs valid 28 times out of 54 (52%, our count), where mathematicians rejected all 36 of their judgements (Inglis and Alcock 2012). How often students passed a flawed proof depended on the error: 14% for an argument from examples, 55% for an error in the logical chain, 77% for an error in the proof's structure; they failed the correct proof 18% of the time (Sommerhoff and colleagues 2016, 66 students, our arithmetic from their percentages). Interview studies report students near chance (Selden and Selden 2003, abstract only) and most mathematics majors failing to reject a flawed analysis proof for a sound reason (Alcock and Weber 2005, known only from another source's account).
- On their own work, learners lean favourable but err both ways. Outside mathematics, students rating their own examples were too high by 23 points on a 100-point scale overall, by 53 on work worth nothing, and too low by 17 on work worth full credit; comparing their work with an expert example cut the overall bias by about 40% but did not remove it (Froese and Roelle 2022, a controlled study, 131 students). In peer comparative judgement, all 29 judgements in which a student met their own script chose it (Jones and Alcock 2014). Two strong students did not notice quantifier errors in their own proofs, and one distrusted a correct proof she had just written (Alcock and Weber, a 2005 conference paper).
- Peers are weak judges too: in one course's weekly peer review, reviewers deemed 38% of 52 incorrect drafts correct (Zerr and Zerr 2011, known only from another source's account). Peer comparative judgement of short calculus explanations, not proofs, agreed with experts at r = 0.77, but novices with no calculus reached 0.64, so part of it is surface (Jones and Alcock 2014).
- Some signal exists: self-efficacy for proof correlated r = 0.30 with performance (Iannone and Inglis 2010); some prospective teachers' evaluations of their own attempts showed they knew their arguments from examples were invalid (Stylianides and Stylianides 2009, abstract only).
- Training learners to explain proofs to themselves improved comprehension of new proofs, with an effect of 0.95 standard deviations in the laboratory and 0.41 in lectures (Hodds and colleagues, read through the thesis). That is about reading proofs, not judging one's own.

**Evidence.** [observation and controlled study; undergraduates; other: university students outside mathematics (Froese and Roelle); H22, P2, P1, H20; InglisAlcock2012, Sommerhoff2016, Selden2003 (abstract only), AlcockWeber2005JMB (second hand), FroeseRoelle2022, JonesAlcock2014, AlcockWeberPME2005, ZerrZerr2011 (second hand), IannoneInglis2010, Stylianides2009 (abstract only), HoddsThesis2014]

**Bears on.** Q90 (may a self-assessed item move a profile entry beyond "reported"), Q93 options (b) and (d), Q108 (d); H22, P2. Against relying on the learner's own verdict as evidence for H22.

**Means for Archē.** On this evidence, a learner's own verdict on their proof, or a self-comparison with a stored proof, should not move a profile entry beyond "reported" (our inference). It may still be worth asking for, as practice and as a measure of how well the learner judges, which can be checked whenever a reliable verdict exists (Q90 option (b)). Peer judging conflicts with the fixed audience, which has no peers, and comparative judgement across learners conflicts with P1. No study concerned self-directed adults; their judgement may be better than undergraduates', but nothing shows it.

**Confidence.** High that undergraduates are poor validators. Medium for self-assessment of proofs specifically, since the controlled evidence on self-comparison is outside mathematics.

### F8. Whether machine feedback on proofs helps learning has barely been measured, and the one controlled test of later performance found no gain

**Found.**

- In a randomised study in a discrete-mathematics course, students given one rubric sentence at a time by an autograder reached higher best scores on three induction problems than students who assessed themselves against the rubric (about 11 points more). The scores were the autograder's own, on the same problems, within one hour; retention and transfer were not tested, and some students reported grades moving with surface edits. Extra credit of about 0.36% of the course grade was at stake, for completion (Zhao and colleagues 2024).
- In a proof course of about 300 students, randomised earlier access to an AI proof-review tool plus a chatbot raised homework scores by about 2.6 points but did not raise scores on the next examination, taken without AI (the estimate was −2.5, not significant). Once both groups had access, more chatbot messages went with lower examination scores, while proof-review requests (which need a proof attempt first) were not reliably linked to scores. Homework and examinations counted toward the grade. The feedback's accuracy was never checked (Chen and colleagues 2026; an earlier preprint's positive final-examination claim was not carried into the later versions).
- Students rated the autograder less accurate and less helpful than human graders (Zhao 2024). In interviews, 12 of 19 students said the AI proof feedback lacked depth compared with teaching assistants' (Chen 2025). Six senior mathematics students found ChatGPT's feedback on geometry proofs focused on structure and trusted it little (Agad and colleagues).

**Evidence.** [controlled study (Zhao 2024; Chen 2026, randomised access); observation; undergraduates; H20, H19, P3, H22; Zhao2024, Chen2026b, Chen2026a, Chen2025, Agad2025]

**Bears on.** H20's last clause (notices what the learner leans on and widens their repertoire): untested. H22. Weakly against assuming that live machine feedback on proofs improves later proving.

**Means for Archē.** Nothing yet shows that machine judgement of a proof teaches. If Archē offers it, it is a hypothesis to test in a prototype, with a delayed test on new proofs as the outcome, not the judge's own score.

**Confidence.** Medium that the evidence is this thin. Low on the direction of any effect.

### F9. Recognising a proof's techniques and matching it to a stored proof is unstudied for proofs

**Found.**

- No study was found that recognises the techniques in a proof, written by a learner or a model (Q95).
- The nearest work labelled which of a stored list of strategies a machine-written solution to a short-answer contest problem (AMC, AIME) used: two models agreed with each other at κ = 0.81 and with humans at κ = 0.79 (κ measures agreement beyond chance, 1 being perfect), on the easier rows where the two models had agreed; about 15% of those labels still differed from the human one (StrategyDiversity, 2026).
- A grader matched each proof to the closest stored reference before grading, and grading improved, but the accuracy of the match was not measured (RefGrader).
- A tutor that translated a learner's natural-language proof into Lean found that giving the model the stored solution helped on net, but 51% of its wrong translations copied a step of the stored solution instead of the learner's; its authors name identifying the learner's approach as the key open problem (LeanTutor; author-written proofs, not learners').
- Judges given a stored route have penalised other routes (Mahinpei, qualitative) and, in the reverse direction, small judges have matched a stored scheme's surface and given full marks to broken proofs (TROJAN, selected cases).

**Evidence.** [observation; other: language models labelling machine-written contest solutions; other: author-written proofs; undergraduates; H20, H3, H6; StrategyDiversity2026, RefGrader2025, Patel2026, Mahinpei2026, TROJAN2026]

**Bears on.** H20's second and third clauses (recognises techniques, shows other approaches); H3; H6; Q95 (blocking), Q97.

**Means for Archē.** "Recognises its techniques" cannot be built on evidence today. Two cheaper routes avoid the problem: the learner names the technique from the library's list and the judge checks the claim (Q95 option (b)), or the system shows other approaches for the theorem without classifying the learner's (Q97 option (b)). Both are our inference.

**Confidence.** Medium that nothing was missed for proofs: two strands searched for it.

### F10 to F12

*To be written from batch 2: formal checking by the learner (S5); autoformalisation then a formal check (S6); how learners use an automatic checker when a check is free, limited or penalised, and rule-checked stand-ins (S8).*
