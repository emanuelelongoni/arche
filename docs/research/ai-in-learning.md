<!-- STATE
Milestone: sweep done (30 November 2026, about 20:20 UTC); raw sweep digest appended below as an interim section, to be removed before the final commit.
Next: completeness critic and gap fill, then draft, attack, corrections, check. A resuming session can draft from the interim section; the downloaded texts were in the scratchpad and are lost.
Workflow run ids: sweep wf_65cb0a98-17a (same-session resume only; a fresh session must rerun the sweep).
Scratch notes live outside the repository and are lost if this session ends; a resuming session restarts the sweep.
-->

# Field H report

Ticket #21. Work in progress: this file holds the plan only.

## Plan

**Scope.** Field H of the vision statement: AI in learning, what it helps and harms, and how reliable its explanations and grading are. Kept only where a finding could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted. Two sibling reports own neighbouring ground: judging written proofs (ticket #12) owns the design of a judge, and the teacher-and-peers design question (ticket #33) owns the ruling on the solitary learner. This report gives the evidence on AI reliability and on AI as a stand-in, and points to them.

**Four sweep clusters**, one agent each, each owning some of the 26 case-study questions routed to H (blocking ones in bold):

1. *Help and harm to learning.* Controlled studies of learners using AI assistants and tutors, kept apart by design: unguarded assistants that give answers, and assistants built to withhold answers (scouting note 3.2.21). Performance while assisted kept apart from unassisted performance later. Dependence, skill loss and "metacognitive laziness". What the AI does that a person opposite the learner would do (ticket #33 addition). Owns Q118.
2. *AI as author and explainer.* Error rates of language models on proofs and explanations, confident wrong answers, agreement with false premises (sycophancy), evaluations by mathematicians, and the quality of AI-written hints, exercises and worked examples made when a unit is authored (P3). Owns Q50, Q62, Q63, Q65, Q71, Q136, Q145, Q165.
3. *AI as judge of learner work*, above all written proofs: agreement with expert graders, which way judges err, biases and manipulability, handwriting, technique recognition, formal entry as an alternative. The protocol is left to ticket #12. Owns **Q93**, **Q94**, **Q95**, Q96, Q97, Q116, Q126, Q127, Q160.
4. *Trust in library content and labels.* What learners infer from labels such as "machine-checked", "reviewed" or "AI-generated", and whether a label changes how closely they read (scouting 3.1.22); automation bias and over-reliance; the effect of an author's authority on how mathematicians read a proof; statement fidelity; what a second agent's review catches; tagging agreement. Owns Q25, Q42, **Q99**, **Q100**, Q101, Q123, Q137, Q164.

**Then:** a completeness critic over the sweep notes, and one to three gap-fill agents; draft by the main session; attack by fresh agents given the report and sources, not conclusions; corrections and section of objections and answers; a check that corrections marked as made appear in the body.


## Interim: raw sweep digest (to be removed)

Agent outputs as returned, unedited. Not findings of this report until the draft states them.

######## C2: AI as author and explainer (Q50, Q62, Q63, Q65, Q71, Q136, Q145, Q165). Notes: /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/notes.md ; manifest: /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/manifest.tsv

### F1: Language models' proofs at olympiad to research level are often wrong. The models almost never say so, and this has held from 2023 to mid-2026 models.
- nums: S2 s4: '(Chat)GPT almost never expressed any form of uncertainty, even if its output has been completely wrong.' S3 s4.2: 'the evaluated LLMs almost always claimed to have solved the problems'. S3 abstract: 'none exceeding a score of 30%, and most achieving only trivial scores below 5%'. S5 Table 1: share correct 'DeepSeek 3.8 ... o1 1.9 ... o3-mini 3.3' (%). S13 s1: 'models almost never abstain from providing a solution attempt, preferring to present convincing but incorrect proofs'; '10% of model solutions contain arguments revealing fundamental misunderstandings'.
- design: S2: 2023 ChatGPT/GPT-4 on graduate texts, rated by mathematicians. S3: 11 reasoning models from early 2025 on USAMO 2025, 6 problems x 4 runs, graded double-blind by 4 former IMO-level experts. S5: 455 IMO shortlist problems, 5 models from early 2025, 7 expert evaluators. S13: 77 research-level problems by over 44 mathematicians, models up to GPT-5.4, graded by each problem's author.
- kind: controlled benchmark with expert graders (models only, no learners) | hyp: P3, P4, H8, H10, H15 | against: Not against any hypothesis. It supports P4's separation of states. It also shows that 'machine-written' must never be read as 'machine-checked'.
- decision: Content state and authorship (Q136, Q123, Q42). A proof or explanation an agent writes cannot carry its own guarantee, so it needs an independent check before it is shown as anything above draft. The confident tone of a model's output carries no information about whether it is correct.
- src: S2, S3, S5, S13 | conf: high for the existence of the pattern; the rates are specific to each model and level

### F2: Capability rose steeply across model generations. In 2023 the models failed at graduate level. In mid-2026 the best system fully solved about half of a set of research-level proof tasks, and some system passed refereeing on 7 of 10 research problems. Strong models still fail many tasks outright.
- nums: S2 abstract: 'GPT-4 can additionally be used for undergraduate-level mathematics but fails on graduate-level difficulty'. S13 s1: 'GPT-5.4 performs best, with an estimated 49% of tasks solved completely, closely followed by GEMINI-3.1-PRO at 46% ... GPT-5.2 and CLAUDE-OPUS-4.6 providing complete solutions for only 32% of tasks.' S12 s1.3: 'a combined total of 7 problems received at least one passing grade'; 'Problem 4 (metric geometry), where no system made substantial progress.'
- design: S2 (2023 models), S3 and S5 (early 2025), S4 (late 2025: GPT-5, Gemini-3-Pro), S13 (GPT-5.4, Gemini-3.1-Pro, Claude-Opus-4.6; 2026), S12 (ChatGPT 5.5 Pro and three academic harnesses; 39 solutions, at least 2 expert referees each; May-June 2026).
- kind: controlled benchmarks with expert graders; one refereed evaluation | hyp: H8, P3, P4, H25 | against: Against treating any fixed error rate as a design constant. Rates for 2023-2025 models (for example S6's 32%) should not be applied to 2026 models.
- decision: Any authoring policy that depends on how good the models are, such as which unit kinds an agent may write or how much checking is needed, goes stale within months. Our own inference: Archē should keep a seeded test set drawn from its own units and re-measure each model before adopting it.
- src: S2, S3, S4, S5, S12, S13 | conf: high for the direction; moderate for exact levels (small, differing problem sets; S12 per-solution pass rates could not be extracted from the text)

### F3: Model errors are often invisible to readers who cannot check the mathematics themselves. Experts needed careful reading to find them, and at one point Tao accepted a misformalised Lean statement that 'looked right'.
- nums: S1 s2.6: 'participants who indicated low confidence ... ended up rating the generation as completely correct even when it was not' (instances, no rate). S1 s3.2: 'coaxing the reader into not recognising errors ... trap of lazy checking'. S11 A.8: 'the error was finally identified, after a careful reading, in Step 3'. S2 App D.2: 'particularly deceiving in this use-case since it may be intensively used by students'. S15: 'the formalization typechecked correctly and "looked" right'.
- design: S1: 25 entries, 261 interactions; mathematicians from undergraduates to professors rated 2023 models. S11: authors of research questions assessing GPT-5.2 Pro and Gemini 3 Deep Think, Feb 2026. S15: Tao, Jan 2026. S2: expert raters.
- kind: observation plus expert testimony | hyp: P4, P3, H10, H22 | against: Weakens P4 as a safeguard if 'draft' content is shown to learners, since readers do not detect the errors the label warns about.
- decision: Q63 option (d), showing unchecked prose under an 'unreviewed' mark. That mark shifts the risk onto the learners least able to see the errors. Our own inference: unchecked AI prose should not reach learners who are new to the topic, or should reach them only after a check.
- src: S1, S2, S11, S15 | conf: moderate (S1 gives instances, not rates)

### F4: Models invent or misattribute sources. Invented facts were the commonest fallacy in early-2025 olympiad proofs. Citation errors persisted in mid-2026 research proofs even when the systems tried to check their own citations.
- nums: S5 s4: 'Inventing Wrong Facts is the most frequent in four of the models and the second most frequent in a fifth'. S3 s5: 'in P6, all four generations include citations to works that we were unable to verify or locate'. S11 A.5: 'confabulating an entire paper and attributing the result to this putative source'. S12 s1.3: 'Despite the fact that the harnesses attempted to check citations, we saw a lot of failures on this front'; Table 5 defines 'incorrect: a citation was given but is wrong, non-supporting, or hallucinated'.
- design: S5: IMO shortlist, early-2025 models, expert evaluators. S3: USAMO 2025. S11: research questions (Feb 2026). S12: refereed research solutions (June 2026).
- kind: controlled benchmarks; refereed evaluation; expert testimony | hyp: H11, P6, H10, P4 | against: Against counting an agent-supplied citation as making a gloss 'sourced'.
- decision: Q63 option (a), allowing only sourced glosses. A source an agent supplies counts as a source only after the cited text has been fetched and found to say the thing. P6's 'checkable reason' needs the same check whenever its reason is a citation.
- src: S3, S5, S11, S12 | conf: high

### F5: Models readily write 'proofs' of false statements that are put to them (sycophancy). The best late-2025 model did so 28.5% of the time and others up to 70%. The rate rises on harder problems and when a model is told it wrote the statement itself. Prompting, best-of-n selection and fine-tuning reduce it but do not remove it.
- nums: Table 1: 'GPT-5 28.5±4.0', 'GEMINI-3-PRO 33.1±4.2', 'DEEPSEEK-V3.1 70.1±4.1' (% sycophantic). s4.2: 'increases typically exceeding 20%' on problems the model could not solve. s4.3: self-sycophancy 'rates rising by up to 15.6%'; 'LLM judges often prefer sycophantic answers over truthful ones'. s4.1: utility vs sycophancy 'Pearson's ρ = −0.68'. Judge validation: 'agreement at 95%' on 240 human-labelled responses.
- design: S4: 501 perturbed statements from 2025 competitions, each checked by an IMO medallist; 11 models, including GPT-5 and Gemini-3-Pro. Covers competition problems up to undergraduate level. No learners.
- kind: controlled benchmark (expert-verified items; outcomes classified by an LLM judge validated against human labels) | hyp: P6, P4, H7, H8, H9 | against: Against Q63 option (b)'s assumption that an adversarial agent reliably finds failures. Against using the authoring model, or a judge drawn from the same pool, as the only check.
- decision: Q62 and Q63. An authoring prompt such as 'explain why compact sets behave like finite sets' will tend to produce a justification for the claim whether or not it is true. Our own inference: ask the agent whether the claim is true, with no claim asserted, and run the adversarial pass separately from the writer. Also bears on Q65: an agent asked to reconcile two explanations is likely to accept the framing it is given.
- src: S4 | conf: high at competition level; extrapolation to undergraduate glosses is our own inference

### F6: An explanation can be false even when the proof beside it is correct. Models handle routine steps in detail and pass over the hard step with phrases like 'standard arguments' or 'trivial'.
- nums: S12 s5.1 (a solution that passed): 'a high-level description of the strategy ... which is at best misleading and at worst simply a false description of what's going on. However, this statement does not play a technical role in the proof'. S12 s1.3: 'meticulous detail while glossing over the most difficult steps, sometimes asserting that a key claim follows from "standard arguments" without justification'. S3 s4.2: 'O3-MINI ... frequently skipped essential proof steps by labelling them as "trivial"'. S11 A.2: models solved a weaker problem, and only 'In some (but not all) cases' said so.
- design: S12: expert referees of research solutions (2026). S3: USAMO 2025 graders. S11: research-question authors.
- kind: refereed evaluation; controlled benchmark; expert testimony | hyp: P4, H6, H3, H1 | against: Against Q101 option (a)/(c): giving a whole explanation one 'checked' state because its proof checks.
- decision: Q63 and Q101. A proof can pass every check while the gloss or proof idea attached to it stays false. 'Machine-checked' should therefore attach to claims, not to a whole explanation, and the idea of a proof (H6) needs its own check. Reviewers should look hardest at the step a text calls standard.
- src: S3, S11, S12 | conf: moderate (few cases, but consistent across sources)

### F7: At university level, the best 2025 models judged counterexample statements true or false with F1 of about 0.77-0.81. They gave a counterexample consistent with the reference in 54-65% of cases, and did worse in topology and real analysis.
- nums: Table 2: 'Gemini2.5-pro 77.0 ... Strict 65.1 ... Loose 75.7'; 'Deepseek-R1 80.7 ... 54.2'; 'OpenAI o1-preview 60.1 ... 39.8'; 'GPT-4o 59.0 ... 19.7'. s6.1: 'topology and real analysis pose greater challenges for LLMs'.
- design: S7 CounterMATH: 1,216 statement-rationale pairs from university counterexample textbooks (algebra, topology, real analysis, functional analysis).
- kind: controlled benchmark (models only; metric scored by GPT-4o, which agreed 93.5% with a human check) | hyp: P6, H1, H4, H7 | against: Weakens Q63 option (b) if the adversarial agent runs unchecked.
- decision: Q62. An agent that searches an explanation for the false beliefs it invites will find some and miss or misstate others, especially in topology, which is the case study's own topic. Recording limits as (false statement, counterexample) pairs (Q62 option b) gives something a second check can verify.
- src: S7 | conf: moderate (reference-alignment metric may undercount valid alternative counterexamples; 2025 models)

### F8: In a randomised study, AI-written worked-solution hints, made ahead of time and checked by a person, produced learning gains not statistically different from human-written hints. Raw hints from ChatGPT-3.5 were wrong 32% of the time. Self-consistency cut errors to about 0-2% in algebra and 13% in statistics. Checking one hint by hand took 37.6 s.
- nums: Abstract: 'failed quality checks on 32% of problems ... reducible to nearly 0% for algebra problems and 13% for statistics problems after applying self-consistency'. Results: 'Elementary Algebra error of 0%, Intermediate Algebra error of 2%, College Algebra error of 2%, and Statistics error of 13%'; 'The average time taken to manually check each hint was 37.60 seconds'. Learning: ChatGPT vs control 'p = 0.011'; human vs control 'p = 0.087'; ChatGPT vs human 'not statistically significantly separable (p = 0.416)'. Discussion: hints 'produced in 1/20th the time'. Methods: disqualified items were removed.
- design: S6: 3 conditions x 4 subjects, N=274. Population: other, adult crowd workers on Mechanical Turk. Material: OpenStax algebra and statistics. One 10-20 minute session; 3-item pre-test and immediate post-test. Learners saw only hints that passed the human check.
- kind: controlled study (RCT) plus error audit | hyp: P3, H25, H8 | against: None directly. Caveats: procedural school-level maths, online adults, immediate test, old model, and learners never saw unchecked AI content. Not evidence for proof-based units.
- decision: Supports P3: AI spent at authoring, with a check, not live. Bears on Q71 and Q136. Self-consistency is cheap and effective when the item has a checkable final answer. It does not check the worked steps, and nothing here covers proof-type keys.
- src: S6 | conf: moderate for procedural items; low for transfer to proof-based units

### F9: A second model is a weak checker of hard proofs. Early-2025 models picked the correct solution from a correct/fallacious pair about as often as chance. LLM graders inflated olympiad scores by up to 22x, and one favoured its own vendor's solutions by 41.3%. A five-vote ensemble did reach 95% agreement with humans on a narrow classification task.
- nums: S5 s5 accuracy: 'DeepSeek 57, Gemini 2.0 49, o1 50, o1-mini 46, o3-mini 52' (%). S3 s4.3: 'inflating the scores by a factor of up to 22'; 'O4-MINI awarded OpenAI-generated responses 41.3% more points'. S4 s3.2: 'A majority-vote ensemble of five calls to GPT-5-mini ... achieved the highest agreement at 95%'.
- design: S5: verifier test on correct/incorrect solution pairs, early-2025 models. S3: o4-mini, o3-mini and Claude 3.7 as graders with a grading scheme. S4: GPT-5-mini 5-vote judge validated on 240 human labels.
- kind: controlled benchmarks | hyp: P4, P3, H10 | against: Against Q71 options that rely on an AI reviewer of AI-written proof keys without measuring its catch rate.
- decision: Q71 and Q164 (another cluster owns Q164). 'Machine-checked' should not mean 'another model agreed' for proofs. A model check may be adequate for narrow classifications, such as whether a statement is false, if it is validated against human labels first.
- src: S3, S4, S5 | conf: moderate (pre-2026 models; the 2026 picture was not measured in my sources)

### F10: Generated variants of items need human filtering, and one expert pass is not enough. Distractors written by models are mathematically valid but rarely match the mistakes real students make.
- nums: S4 s3.1: 'a corpus of 600+ challenging problems' became 501 samples after the expert discarded 'meaningless or trivially easy' perturbations; the second review 'flagged three problems: two with near-trivial perturbations and one whose perturbed statement may be true'. S8 Table 1: best 'Exact 10.95' (%) match with human distractors; s3.4: 'GPT-4 can often generate mathematically valid distractors but is unaware of what errors or misconceptions are common among real students'. S9: 'relative improvement of 6.4%' when the correct solution is given.
- design: S4: GPT-5-mini generated false variants of 2025 olympiad statements; an IMO medallist filtered them, then a second author reviewed a sample of 100. S8: GPT-4 distractors for Eedi school maths multiple-choice items compared with human-written ones. S9 (abstract only): anchoring generation on the correct solution helps.
- kind: controlled benchmark construction (S4); benchmark (S8, school level) | hyp: P3, P4, H8 | against: Against Q71 option (b)/(c) as a single unmeasured pass.
- decision: Q71. Variants need a check, with a residual defect rate of about 3% after one expert pass in S4. Decoys meant to catch a specific misconception should be anchored on a verified solution and on observed learner errors, not left to the model's guesses.
- src: S4, S8, S9 | conf: moderate (S4 is olympiad level; S8 and S9 are school level)

### F11: AI concept tagging of course material agreed with human tags on only 35-56% of items, yet experts preferred the AI tag in about two-thirds of the mismatches. In 2023 ChatGPT over-listed the prerequisites of theorems, sometimes including results that follow from the theorem itself.
- nums: S18 abstract: 'accurately matched KCs for 56% of Chemistry and 35% of E-Learning MCQs'; 'Human evaluators favored LLM-generated KCs ... approximately two-thirds of the time'. S2 App D.2: 'typically requested way more than the necessary theory—occasionally even results that only follow from the theorem which was asked for'.
- design: S18: GPT-4 knowledge-component tags for Chemistry and E-Learning course multiple-choice items at 'undergraduate and masters' level, compared with human tags; three domain experts per subject judged the mismatches. S2: ChatGPT (Jan 2023) on its 'Search-Engine-Aspects' items.
- kind: benchmark with expert judgement (S18); expert-rated benchmark (S2) | hyp: H21, H22, P2, H11 | against: Weakens Q50 option (b), letting the system infer the formulation silently.
- decision: Q50 and Q145. Reading an upload into a list of concepts or a target formulation has no single right answer, and the AI's list will differ from any human's. Our own inference: show the parsed list and the chosen formulation to the learner for confirmation (Q50 option a), and treat upload-derived profile evidence as low-confidence.
- src: S2, S18 (S10 checked and found too weak: vocational skills, similarity metrics only) | conf: low-moderate (no mathematics study; 2023-2024 models)

### F12: Expert testimony from 2025-2026: a correct machine proof can still lack the insight a human proof carries. Agents writing unit by unit will not flag badly set-up definitions. A formal statement can typecheck and still say the wrong thing.
- nums: S14 Tao: machine-generated proofs 'may indeed be completely correct and pass all verification tests, yet lack the penumbra of additional insight and understanding'. Myers (a web-search summary misattributed this to Tao): 'An AI might readily produce 1000 proofs based on awkwardly set up definitions ... without complaining'. Chow (contrary view): 'If a mathematical argument has been properly vetted then its origin doesn't matter, surely?' S15: 'n^(3/2) was in fact interpreted as n^1'; such tools 'may not "notice" that the sublemma was suspiciously easy'.
- design: S14: Lean Zulip public thread, Nov 2025 (T. Tao, J. Myers, T. Chow). S15: Tao, Jan 2026.
- kind: expert testimony | hyp: H8, P4, P8, H10, P5, Q136 | against: Partly against H8, as expert testimony (Tao, Myers); Chow argues for it.
- decision: H8's 'who or what produced a proof does not matter' holds for correctness but is contested for explanatory value. Q136: someone has to look across units for poor definitions, because agents writing unit by unit do not. P4/P8: 'machine-checked' certifies the formal statement, not that it matches the prose.
- src: S14, S15 | conf: moderate (testimony from leading experts, not studies)

### F13: Expert human grading of model proofs is itself inconsistent: graders gave exactly the same score in only 56.2% of cases.
- nums: S13 s3: 'Graders assign exactly the same overall progress score in 56.2% of cases and agree within one point in 89.6% of cases. Agreement across the binary categories ranges from 66.7% to 93.7%'.
- design: S13: a subset of model answers to research-level problems, each graded more than once by different mathematicians.
- kind: observation (grader-reliability sub-study) | hyp: P4, H10 | against: Weakens P4's third state as a strong guarantee for advanced units.
- decision: What 'reviewed by a human' claims (Q137, Q100, Q136). One reviewer's pass is a noisy signal at advanced levels, so the state should name who reviewed and against what criteria.
- src: S13 | conf: low-moderate (small sub-study, details in an appendix not read)

### F14: Cost per authored item, dated. AI proof attempts cost from under $1 to over $200 per small problem set in spring 2025, and from $8 to $951 per research problem in June 2026, depending on the system. A human check of one procedural hint took 37.6 s, against a cited 11-25 minutes to author one item by hand.
- nums: S3 Table 1, cost in USD for 6 problems x 4 runs: 'DEEPSEEK-R1 (05/28) ... 0.91'; 'O3 ... 24.17'; 'O1-PRO ... 228.15'. S12 Table 4 totals for 10 problems: 'Total ... 3186 ... 4799 ... 117 ... 1014'; 'gemini-3.1-pro-preview list rates ($2.00/M input, $12.00/M output)'. S6: '37.60 seconds' per hint check; 'between 11 and 25 minutes per problem' for human authoring (cited).
- design: S3 (USAMO, spring 2025), S12 (research problems, May-June 2026), S6 (2023).
- kind: reported costs inside controlled evaluations | hyp: H25, P3, H8 | against: Not against any hypothesis.
- decision: Q165: budgeting AI spend per unit at authoring time. The cost of a hard proof attempt varies about 40-fold across systems, and harnesses that improve quality multiply cost. The cost per learner act was not measured in my material; the engineering report owns it.
- src: S3, S6, S12 | conf: moderate for the figures as dated; prices move quickly

## Verdicts
- Q50: answers in part — F11. In S18, GPT-4 concept tags matched human tags on only 35-56% of items, and experts preferred the AI tag in about two-thirds of mismatches. In S2 (2023), ChatGPT over-listed prerequisites, sometimes including results that follow from the theorem. No study on choosing between statements that share a name. This favours having the learner confirm the formulation over silent inference.
- Q62: answers in part — F7: on university counterexample statements, the best 2025 models scored F1 of about 0.77-0.81 and gave a reference-consistent counterexample 54-65% of the time, weaker in topology and real analysis (S7). F5: models argue for false premises put to them (S4). An adversarial search for limits finds some false beliefs and misses others. Recording (false statement, counterexample) pairs makes the limits checkable.
- Q63: answers in part — F6: a gloss can be false while the proof is correct (S12). F4: citations supplied by agents are often invented or do not support the claim, even when the system checks its citations (S3, S5, S11, S12). F3: readers who cannot check rate wrong text as correct (S1, S2). F5: sycophancy undermines an unchecked adversarial agent. No evidence on whether naming a mathematician who holds the view helps.
- Q65: does not bear — No study found on reconciling explanations that seem to disagree. The only indirect evidence is S4: sycophancy suggests an agent asked to reconcile two explanations will accept the framing it is given. The cluster had no blocking questions; two arXiv queries and one web search on adjacent topics returned nothing relevant.
- Q71: answers in part — F8: 32% of raw AI hints were wrong; self-consistency cut errors to 0-2% in algebra and 13% in statistics; a human check took 37.6 s per hint (S6). F10: in S4 an expert filtered the generated variants (600+ became 501) and a second review still flagged 3/100 as defective; S8 distractors were valid but did not match real student errors. F9: models check hard proofs weakly (S3, S5). No reliable automatic check was found for proof-type keys.
- Q136: answers in part — F1, F2, F6: by 2026 agents write correct research-level proofs about half the time, while passing over hard steps and getting citations wrong (S12, S13). F8: AI-written hints teach as well as human hints once a person has checked them, at 1/20 of the authoring time (S6). F12: Tao says correct machine proofs can lack insight, and Myers that agents do not flag bad definitions. Together these argue against 'agents write everything unchecked'; mixed authorship with checks fits the evidence. No study compares learning proof-based maths from AI-written and human-written units.
- Q145: answers in part — Same evidence as Q50: agreement of AI concept tagging with humans is 35-56% (S18). No study found on reading a learner's uploaded notes into a list of things already met.
- Q165: answers in part — F14, dated figures. S3 (spring 2025): $0.91-$228 per USAMO set of 6 problems x 4 runs. S12 (June 2026): $8-$951 per research problem, totals $117-$4,799 for 10 problems, Gemini-3.1-Pro list price $2/M input and $12/M output tokens. S6: 37.6 s of human checking per hint. The cost per learner act was not found; the engineering report owns it.
## Sources
- S1 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2306.01694.txt | Collins KM, Jiang AQ, Frieder S, et al. Evaluating language models for mathematics through interactions. PNAS 2024; arXiv 2306.01694v2 | https://arxiv.org/abs/2306.01694 | F3
- S2 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2301.13867.txt | Frieder S, et al. Mathematical capabilities of ChatGPT. NeurIPS 2023 Datasets and Benchmarks; arXiv 2301.13867v2 | https://arxiv.org/abs/2301.13867 | F1, F2, F3, F11
- S3 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2503.21934.txt | Petrov I, Dekoninck J, et al. Proof or Bluff? Evaluating LLMs on 2025 USA Math Olympiad. AI4MATH@ICML 2025; arXiv 2503.21934v6 | https://arxiv.org/abs/2503.21934 | F1, F4, F6, F9, F14
- S4 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2510.04721.txt | Petrov I, Dekoninck J, Vechev M. BrokenMath: a benchmark for sycophancy in theorem proving with LLMs. ICML 2026; arXiv 2510.04721v2 | https://arxiv.org/abs/2510.04721 | F2, F5, F9, F10
- S5 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2504.01995.txt | Mahdavi H, Hashemi A, et al. Brains vs. Bytes: evaluating LLM proficiency in olympiad mathematics. arXiv 2504.01995v2 (2025) | https://arxiv.org/abs/2504.01995 | F1, F4, F9
- S6 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/pardos_plos.txt | Pardos ZA, Bhandari S. ChatGPT-generated help produces learning gains equivalent to human tutor-authored help on mathematics skills. PLOS ONE 19(5): e0304013 (2024) | https://doi.org/10.1371/journal.pone.0304013 | F8, F14
- S7 | read in part (abstract, sections 3-4, Table 2, section 6.1) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2502.10454.txt | Li Y, Kuang J, Huang H, Xu Z, et al. One example shown, many concepts known! Counterexample-driven conceptual reasoning in mathematical LLMs (CounterMATH). ICML 2025; arXiv 2502.10454v2 | https://arxiv.org/abs/2502.10454 | F7
- S8 | read in part (abstract, section 3, Table 1) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2404.02124.txt | Feng W, Lee J, McNichols H, Scarlatos A, et al. Exploring automated distractor generation for math multiple-choice questions via large language models. Findings of NAACL 2024; arXiv 2404.02124v3 | https://arxiv.org/abs/2404.02124 | F10
- S9 | abstract only | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2603.15547.txt | Zengaffinen Y, Opedal A, Rooein D, Srivatsa KV, Sonkar S, Sachan M. Can LLMs model incorrect student reasoning? A case study on distractor generation for multiple-choice questions. arXiv 2603.15547v2 (2026) | https://arxiv.org/abs/2603.15547 | F10
- S10 | read in part (abstract, metrics, results table) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2507.18479.txt | Le NL, Abel M-H. How well do LLMs predict prerequisite skills? Zero-shot comparison to expert-defined concepts. arXiv 2507.18479 (2025) | https://arxiv.org/abs/2507.18479 | Checked for Q50/Q145 and found too weak (vocational skills, similarity metrics only); listed as a gap
- S11 | read in full (question statements skimmed) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2602.05192.txt | Abouzaid M, Blumberg AJ, Hairer M, Kileel J, Kolda TG, Nelson PD, Spielman D, Srivastava N, Ward R, Weinberger S, Williams L. First Proof. arXiv 2602.05192v2 (2026) | https://arxiv.org/abs/2602.05192 | F3, F4, F6
- S12 | read in part (sections 1-2, section 5 tables, Problem 1 reviews) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2606.18119.txt | Abouzaid M, Srivastava N, Ward R, Williams L, et al. First Proof Second Batch. arXiv 2606.18119v1 (2026) | https://arxiv.org/abs/2606.18119 | F2, F4, F6, F14
- S13 | read in part (abstract, section 1, section 3 grader reliability, section 4.2) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2509.26076.txt | Schmitt J, et al. IMProofBench: benchmarking AI on research-level mathematical proof generation. arXiv 2509.26076v3 (2026) | https://arxiv.org/abs/2509.26076 | F1, F2, F13
- S14 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/zulip_aiproofs.txt | Lean community Zulip public archive, thread 'Discussion: AI-written mathematical proofs' (Nov 2025); posts by T. Tao, J. Myers, T. Chow | https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Discussion.3A.20AI-written.20mathematical.20proofs.html | F12
- S15 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/zulip_autoformal.txt | Tao T. 'A small cautionary tale with autoformalization'. Lean Zulip archive, 10 Jan 2026 | https://leanprover-community.github.io/archive/stream/423402-PrimeNumberTheorem+/topic/A.20small.20cautionary.20tale.20with.20autoformalization.html | F3, F12
- S16 | search snippet only (SSRN download refused, HTTP 403); owner to fetch | - | Kumar H, Rothschild DM, Goldstein DG, Hofman JM. Math education with large language models: peril or promise? AIED 2025, LNCS 15880:60-75; SSRN 4641653 | https://papers.ssrn.com/abstract=4641653 | Null-search note only; no numbers used
- S18 | read in part (abstract, section 3) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c2/texts/2405.20526.txt | Moore S, Schmucker R, Mitchell T, Stamper J. Automated generation and tagging of knowledge components from multiple-choice questions. Learning@Scale 2024; arXiv 2405.20526 | https://arxiv.org/abs/2405.20526 | F11
- S19 | abstract only (via OpenAlex; ACM PDF refused, HTTP 403) | - | Jury B, Lorusso A, Leinonen J, Denny P, Luxton-Reilly A. Evaluating LLM-generated worked examples in an introductory programming course. ACE 2024 | https://doi.org/10.1145/3636243.3636252 | Note that AI worked-example studies measure perception, not learning
## person_opposite
In this material the person opposite the learner does three things: writes help ahead of time, checks content before learners see it, and grades or referees proofs. AI stood in for the writer. In S6, AI hints made ahead of time taught as well as human hints, but only after a person checked each one (37.6 s per hint); the AI did not replace the checker. In S1 the learner had to be their own checker, and uncertain users accepted wrong text as correct. Attempts to replace the grader or referee failed for hard proofs: LLM graders inflated scores up to 22x and favoured their own vendor's solutions (S3), and early-2025 models picked the correct solution from a pair at chance level (S5). Even expert human graders agreed exactly only 56.2% of the time (S13). In expert testimony (S14), Tao says the human process of proving yields insight that the finished machine proof lacks. Nothing here shows AI standing in for a reviewer of proof-based content, and nothing tested a learner working alone with AI-written proof material.
## not_found_and_flags
Not found: (1) any controlled study at university proof level comparing learning from AI-written and human-written explanations, worked examples or exercises; (2) error rates of models writing hints, heuristics or intuitive glosses for undergraduate-and-above mathematics; (3) anything on reconciling explanations that seem to disagree (Q65); (4) accuracy of AI reading a learner's own notes or uploads into a list of things met (only S18, on course items, and S10, vocational skills); (5) the cost per learner act. Flags: S16 (Kumar et al. 2025, about 1200 participants, incorrect LLM explanations) is snippet only and the owner should fetch it. S19's ACM PDF was refused, and so was SSRN. The per-solution pass rates in S12 Table 3 are coloured cells and could not be extracted. A web-search summary misattributed J. Myers's '1000 proofs' remark to Tao; it is corrected here. The vendor claims of IMO 2025 gold medals and Tao's 'ready for primetime' (OpenAI Academy page) were not verified and are not used. MathArena's own pages were not read; its results appear only through S3 and S4 by the same group. S2's original arXiv v2 is from 2023; S3, S4 and S13 are revised versions dated November 2026.
## left_out
Live AI tutoring and AI grading of learners' own proofs belong to other clusters, though S3, S5 and S13 touch them. S10 (vocational prerequisite skills, similarity metrics only) was too weak to carry a finding. The 2023 pilot version of Pardos & Bhandari was superseded by the PLOS ONE paper. S9 was read only at abstract level. A 2025 secondary-school LearnLM tutoring RCT was seen only in a search summary and is about live tutoring, not authored material. FrontierMath and RealMath, answer-based research benchmarks, were not read, because answer-only scoring overstates proof ability (S5 Table 2: correct proof given a correct final answer 0-14.3%).
## ideas_not_considered
(1) Write authoring prompts as neutral true/false questions ('is it true that compact sets behave like finite sets in respect X?'), never as 'explain why X', since models argue for claims put to them (S4). (2) Use the BrokenMath pipeline in reverse to make 'find the flaw' exercises for learners: subtly falsified statements, checked by a person, so that model sycophancy becomes material for teaching. (3) Store the agent's prompts and intermediate attempts with each unit, as Tao suggests (S14), so a reviewer can see how it was made. (4) Keep a seeded test set of the library's own units with planted errors, and measure each new model's catch rate before trusting it for any unit kind. Rates move fast (F2) and are biased within a model family (S3). (5) Check every citation mechanically against the cited text before it counts as a source (F4). (6) Reviewers should read hardest at steps a text calls 'standard' or 'trivial' (F6). (7) Use self-consistency only for items with a checkable final answer (S6); it votes on the answer, not on the reasoning.
## search_log
3 web searches (standard mode): Kumar et al.; Tao's statements; RCTs of AI-written vs human-written material. About 13 arXiv API queries, 6 OpenAlex queries, and 1 Semantic Scholar query (refused, HTTP 429). 15 arXiv PDFs plus the PLOS ONE PDF downloaded and extracted; 2 Lean Zulip archive pages fetched with curl and converted with python3 -I. Failed or refused downloads: 3 (SSRN 403, ACM 403, an empty eScholarship file). Every lead was located and checked. Collins, Frieder, Petrov (Proof or Bluff), Mahdavi, BrokenMath and Pardos & Bhandari all exist and say what was claimed; Pardos & Bhandari is the PLOS ONE 2024 version, and arXiv 2302.06871 is an earlier pilot. Tao's testimony was found through the Lean Zulip archive.

######## C1: Help and harm to learning (what AI assistance does to learning). Notes: /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c1/notes.md ; manifest: .../sweep/c1/manifest.tsv ; texts: .../sweep/c1/texts/

### C1-F1: An assistant that hands out answers can raise scores during practice and lower scores later without it. An answer-withholding tutor that holds a stored solution removed the harm but added no gain on the later test.
- nums: Bastani, Main Results: "GPT Base and GPT Tutor substantially increased student scores in the GPT-assisted practice sessions by 0.137 and 0.361 (out of 1)". Table 1, exam: GPT base -0.054* (SE 0.022); GPT tutor -0.004 (SE 0.013); control mean 0.321. Intro: "worse than students in the control arm by 17%; this negative effect is essentially eradicated in the GPT Tutor arm, though we still do not observe a positive effect". Mechanism: GPT Base "gives a correct answer only 51% of the time"; the crutch effect, not the model's errors, drove the result.
- design: RCT randomised by classroom (~50 classes), nearly 1,000 school pupils in grades 9-11 at one high school in Turkey. Four 90-minute sessions in Fall 2023. Closed-book exam in the same session; no delayed test.
- kind: controlled study (preregistered cluster RCT) | hyp: P3 (supports keeping answer-giving AI out of practice); P2 and H22 (assisted success is not evidence of skill); H18 | against: Short-term only, one school, GPT-4 as of 2023. The guarded tutor needed teacher-written solutions for every problem ("labor-intensive").
- decision: Whether any help during practice may produce the solution, and whether attempts made with help count toward the knowledge profile.
- src: bastani2025 (read in full); dang2026 (re-expresses the effect as -0.19 SD) | conf: moderate for school pupils on short-term outcomes; low when transferred to adults doing proofs

### C1-F2: Harm is not the general result. Across controlled studies with an unassisted outcome the average effect is small and positive, and several studies of adults or undergraduates found gains or nulls. Harm appears where the AI can do the very task being practised and the learner hands it over.
- nums: Contractor sec 4.2: "the random-effects grand mean across the 14 studies is 0.19 SD (95 percent confidence interval 0.08 to 0.29)". Contractor (undergraduates, unguarded ChatGPT): "7.2 percentage points ... 0.28 SD" immediately; "One week later ... 3.9 pp higher ... or 0.21 SD". Fischer: textbook-grounded GPT-4 tutor "outperform control group students by 0.34 sd (p < 0.01)". Lehmann Study 2: "the treatment effect is not significant (column 1, p = 0.580)". Maier H1: "OR = 0.80, 95% CI [0.42, 1.51] ... p = .244".
- design: Contractor: proctored RCT, 211 undergraduates (205 at one week), Middlebury. Fischer: lab RCT, 334 university students in Berlin, test immediately after. Lehmann: lab RCTs with 107 and 69 students from a German university lab pool. Maier: online RCT, 704 UK adults on Prolific, fraction arithmetic. Every study is a single session or one week.
- kind: controlled studies; one secondary random-effects pool | hyp: P3: evidence goes AGAINST justifying it on the grounds that AI harms learning; it can rest only on cost or on the substitution risk. H19, H25. | against: Bastani (F1) and Bassner 2026 (known only from Contractor's account) show nulls or losses. The pooled 14 studies mix school pupils, medicine, language and coding.
- decision: Whether P3 is a learning rule or only a cost rule, and whether to allow an explanation-only AI grounded in the library.
- src: contractor2026 (read in part, incl. Appendix B.7); fischer2025 (read in part); lehmann2025 (read in part); maier2026 (read in part); bastani2025 | conf: moderate that harm is not universal; low on any long-run effect

### C1-F3: How the learner uses the AI predicts learning better than whether they have access. Asking for explanations or checking one's own ideas goes with learning; delegating the solution goes with less understanding. In undergraduate linear-algebra proof homework the written proof was the part most often handed over.
- nums: Lehmann Study 3: copy/paste "decreased topic understanding (column 2, p = 0.009) and increased topic volume (column 3, p = 0.033)"; "42% of messages asking for a solution were sent without a single attempt". Shen: AI use cut the quiz score "by 15.4% or two grade points (Cohen's d = 0.738, p = 0.010)"; the "Conceptual Inquiry (n=7)" group scored high. Kontorovich: "In 53 of the 59 cases (90%), the submission reproduced the LLM's product or revised it only slightly"; "Of the 16 chatlogs that involved checking, only one (6%) ended in copy-paste".
- design: Shen: preregistered RCT, n=52 professional or freelance developers recruited on a crowd-work platform, one hour, quiz immediately after. Kontorovich: observational, 23 first-year linear algebra undergraduates (prospective teachers) in Israel, three homework tasks across a semester, no control group. Use-type comparisons are not randomised.
- kind: controlled studies (exploratory subgroup analyses) plus observation | hyp: H20, P2, H22 (a typed proof written with AI help is not evidence); H1, H3 | against: Learners who understand more may choose to explain or check, so the direction of cause is unproven (Kontorovich's own caveat).
- decision: No help may produce proof text, and measuring understanding cannot rely on written products made with AI. This bears on Q93 and on what the profile reads.
- src: lehmann2025; shen2026 (read in part); contractor2026; kontorovich2026 (read in part) | conf: moderate on the direction; the use-type splits are correlational

### C1-F4: Learners overestimate what they learned with AI, and performance while assisted overestimates later unassisted performance.
- nums: Bastani: GPT Base students "did not perceive that they performed worse or learned less"; GPT Tutor students "perceived that they performed significantly better". Lehmann sec 9.3: LLM access raises perceived learning, "positive and significant (column 1: p = 0.044)", after controlling for actual learning. Wu: "for AI users, Phase 3 performance was overestimated by 0.22 reward-rate units on average". Contractor (contrary in part): only the treated group's prediction "comes close to our estimate".
- design: Wu: randomised, 124 US adults with at least a bachelor's degree on Prolific (mean age 40), one session of logic puzzles. Others as above.
- kind: controlled studies | hyp: P2 and H22 (supports drawing the profile only from unassisted work, with stated confidence); P7; Fixed aim 1 (judge by understanding, not the feeling of it) | against: In Contractor, students who had used AI judged its effect roughly correctly.
- decision: The profile must not use self-reports or AI-assisted successes as evidence of understanding; assisted and unassisted events are recorded apart.
- src: bastani2025; lehmann2025; wu2026 (read in part); contractor2026 | conf: moderate

### C1-F5: Static hints written in advance help less than interactive help, both human and supervised AI: much less on immediately correcting a mistake, somewhat less on the first item of the next unit. Pre-AI research on tutoring systems agrees that hints "help only so much": learners often skip through hint levels or avoid help, and a bottom-out step helps mainly when the learner explains it to themselves.
- nums: Eedi: next-unit first question correct: "66.2% [61.1%, 71.2%]" with LearnLM, "60.7% [55.8%, 65.4%]" with a human tutor, "56.2% [54.2%, 58.2%]" with a static hint. Second attempt: human 91.2%, static hint 65.4%, LearnLM 93.0%. Aleven: learners "viewed 68 % of the hint levels prior to the last for less than 1 second"; "even after 3 errors on a step, the student's next action was a hint request only 34 % of the time"; hints help most "when the student has a medium level of skill"; "spontaneous self-explanation does not occur often".
- design: Eedi: 165 school pupils (Years 9-10) in five UK schools, May-June 2025; LearnLM drafted every message under a supervising human tutor. Aleven: review covering mostly high-school intelligent-tutor studies.
- kind: controlled study (exploratory RCT by an industry team) plus an expert review of controlled and log-mining studies | hyp: P3 (evidence AGAINST its cost to learners: P3 leaves only the weaker kind of help); H25; Q118 options (a) and (b) | against: The Eedi AI was supervised by a person (76.4% of drafts approved with zero or minimal edits) and the authors make the model, so the result says nothing about unsupervised live AI. The next-unit gain over human tutoring has an interval that crosses zero ([-1.4, +12.4] pp).
- decision: Q118: depth of the hint ladder; making the last rung the next step of the stored proof plus a prompt to explain it; whether to offer live help at cost.
- src: eedi2025 (read in part); aleven2016 (read in part) | conf: moderate for school pupils; low for proof-level hints for adults

### C1-F6: AI used when content is made can write hints and explanations that teach about as well as human-written ones, but many drafts are wrong until checked.
- nums: Pardos: "ChatGPT-generated help failed quality checks on 32% of problems ... reducible to nearly 0% for algebra problems and 13% for statistics problems after applying self-consistency". Gains: ChatGPT hints 17.00%, human-written hints 11.62%, control 1.85%; ChatGPT vs human "not statistically significantly separable (p = 0.416)". Checking took "37.60 seconds" per hint. Kumar (snippet): "1200 participants"; LLM explanations beat seeing only the answer, "largest for those who attempted problems on their own first".
- design: Pardos: randomised, 274 adult Mechanical Turk workers, one 10-20 minute session; the post-test repeated the pre-test items. Kumar: preregistered experiment with online adults (not read).
- kind: controlled studies | hyp: P3 and H8 (supports spending AI at authoring time); H10, P4 (a check step is needed); Q71 | against: Pardos had a pre-test imbalance: the ChatGPT arm started at 43.5% against about 55% in the other arms, so regression to the mean may inflate its gain (our own inference).
- decision: Whether hint ladders and explanations are drafted by AI when a unit is made, and what check is required before a learner sees them.
- src: pardos2024 (read in part); kumar2025 (search snippet only) | conf: moderate for school-level algebra; unknown for proofs

### C1-F7: Showing learners how they themselves used help modestly reduced answer handover and slightly improved unaided results. A points penalty for help did not. A per-request cost cut requests only weakly.
- nums: Maier: offloading "OR = 0.47, 95% CI [0.22, 1.00] ... p = .026"; unaided score "OR = 1.51, 95% CI [0.98, 2.33] ... p = .030" (p-values one-sided); reward: offloading OR 0.66 [0.31, 1.40], p = .139. After handing over one answer, learners handed over the next "in 69.7% of the cases without metacognitive feedback and 55.9% with". Wu: low-cost vs high-cost "6.67 vs. 3.33 requests; ... p < 0.10"; Phase 3 accuracy "did not differ across conditions (ANOVA: F = 0.097, p = 0.91)".
- design: Maier: 704 UK adults on Prolific, aged 18-80, fraction practice, unaided test immediately after. Wu: 124 US adults with degrees, logic puzzles; the help was a simulated, perfectly correct reveal of part of the stored solution.
- kind: controlled studies (preregistered) | hyp: Q118 (what taking help writes to the profile); P1 (a points penalty failed); H17, H22 | against: Effects are marginal; both confidence intervals touch 1.
- decision: Record each use of help in the profile and show it back to the learner as information; do not charge a cost or score for it.
- src: maier2026; wu2026 | conf: low (small effects, one-sided tests, single sessions)

### C1-F8: Withholding answers has costs too. Many students bypass guardrails when a solution button exists, and forcing study before AI access did worse than open access in one lab study.
- nums: Fischer: "unrestricted access outperforms restricted access by 0.21 sd. This difference is marginally significant (F-test p = 0.066)"; restricted access produced "intensive bursts of prompting that disrupt learning flow". Kapoor: "50% of the 885 students used the 'See Solution' feature for at least one problem and 14% used it for all three"; low performers used it more.
- design: Fischer: 334 university students, Berlin. Kapoor: 885 undergraduates in an introductory programming course, observational.
- kind: controlled study plus observation | hyp: H18 (attempt first before being shown), H19, P3 | against: Kumar's snippet says gains were largest when learners attempted first.
- decision: Whether help is locked behind a forced attempt or delay; whether the full stored proof is always one click away.
- src: fischer2025; kapoor2026 (abstract only); myung2026 (known only from Maier's account) | conf: low

### C1-F9: The meta-analyses that report large ChatGPT benefits are unreliable: one was retracted, a reanalysis for publication bias erases its effect, and the pools treat performance with the tool as learning.
- nums: Retraction: "due to concerns relating to discrepancies in the meta-analysis". Bartos: the effects "greatly diminish once publication bias is accounted for, and the evidence in favor of the benefits disappears". Deng: "lack of power analysis and concerns regarding post-intervention assessments". Dang & Behrman: "0.71 SD across 51 effect sizes (Deng et al. 2025)"; such syntheses "treat performance with the tool as learning".
- design: Mostly university students, much of it language education (Deng).
- kind: meta-analyses (graded by the designs pooled: mostly short, unproctored, non-preregistered experiments) | hyp: How every Archē report weighs evidence (report criterion 3) | against: Wu et al. 2026 (35 studies) reports no publication bias, abstract only.
- decision: Which effect sizes the synthesis may cite. Do not use g = 0.87.
- src: wangfan_retraction (read in full); bartos2025 (abstract only); deng2025 (abstract only); wu2026meta (abstract only); dang2026 | conf: high that these pools overstate learning

### C1-F10: There is almost no controlled evidence on adults over months. Multi-week trials are of school pupils; the four-month adult study is underpowered and contested; one 8-week university RCT (rule-based, non-LLM prompts) found reliance rather than learning once the AI was removed.
- nums: Darvishi: "1625 students across 10 courses"; "students tended to rely on rather than learn from AI assistance". Kosmyna Session 1: "83.3 % of participants (15/18) failed to provide a correct quotation" against 11.1% in the other groups. Stankovic: "approximately N = 159 participants would be required". Dang & Behrman: "The short follow-ups ... provide limited evidence on retention and transfer."
- design: Darvishi: university students, peer-review writing, 4+4 weeks. Kosmyna: 54 participants, essay writing, four sessions over four months.
- kind: absence of evidence; one RCT read as abstract only | hyp: H13, H22 (learning over years); Fixed 2 | against: none
- decision: A prototype must measure delayed unassisted retention over months before any live help is allowed in ordinary sittings.
- src: darvishi2024 (abstract only); kosmyna2025 and stankovic2026 (read in part); eedi2025; dang2026 | conf: high that the gap exists

### C1-F11: Who benefits is inconsistent: one study found AI hurt low-prior-knowledge learners, another found the largest gains for them, and pre-AI hint work says hints help mid-skill learners most.
- nums: Lehmann: "treated subjects who scored lower on the pre-test understood significantly less than control subjects (column 2: p = 0.043)". Fischer: "most effective for students with lower baseline knowledge and stronger self-regulation". Bastani: "limited to no statistically significant support for heterogeneous treatment effects".
- design: as above
- kind: controlled studies (subgroup analyses) | hyp: P-field and H23 (help policy computed from the profile); H22 | against: Direct contradiction between studies; the question is open.
- decision: Whether the type or amount of help depends on the learner's profile.
- src: lehmann2025; fischer2025; aleven2016; bastani2025 | conf: low

## Verdicts
- Q118: when a learner working alone is stuck and live AI is excluded, what help exists, and what does taking help write to the profile?: answers in part — Help options: pre-written static hints are clearly weaker than interactive help for immediate correction, and modestly weaker (56.2% vs 60.7% human vs 66.2% supervised AI) on the first item of the next unit (Eedi; school pupils). Hint ladders help "only so much": learners skip hint levels (68% viewed for under 1 second) or avoid help (34%), and they help most at medium skill. A bottom-out step (here, the next step of the stored proof) works like a worked example and helps if the learner explains it to themselves, which rarely happens unprompted. So pair the reveal with a prompt to explain it (Aleven; our own inference for proofs). Hints and explanations drafted by AI when the unit is made teach as well as human-written ones once checked, but 32% failed the check before mitigation (Pardos; Kumar snippet). This is the P3-compatible route. Live AI: a guarded tutor with stored solutions avoided harm (Bastani) and a structured one beat active learning (Kestin), but no study tests unsupervised live AI on proofs. What the profile records: assisted performance overestimates unassisted performance (Wu, Bastani), and perceived learning is inflated (Lehmann, Bastani). So record help as a separate, assisted event and look for evidence in a later unaided attempt (our own inference). Showing learners their own help use reduced answer handover a little (Maier). Costs or points barely changed behaviour (Wu weak, Maier null). Not covered: proof-level hints, adults studying alone, horizons longer than a week, and which impasses can be foreseen.
## Sources
- bastani2025 | read in full (main text via Europe PMC; SI not read) | texts/bastani.txt | Bastani H, Bastani O, Sungu A, Ge H, Kabakci O, Mariman R (2025). Generative AI without guardrails can harm learning. PNAS 122, e2422633122 (affiliation-only correction e2518204122) | https://doi.org/10.1073/pnas.2422633122 | F1, F4
- kestin2025 | read in full (main text) | texts/kestin.txt | Kestin G, Miller K, Klales A, Milbourne T, Ponti G (2025). AI tutoring outperforms in-class active learning. Scientific Reports 15:17458 | https://doi.org/10.1038/s41598-025-97652-6 | Q118 live-tutor evidence. RCT with 194 Harvard physics undergraduates, crossover over two lessons, immediate post-test. AI tutor had stored step-by-step solutions. Effect 0.63 SD from a regression that adjusts for time on task; 0.73-1.3 SD by quantile regression.
- lehmann2025 | read in part (Studies 1-3, exploratory analyses, perceived learning; appendix not read) | texts/lehmann.txt | Lehmann M, Cornelius PB, Sting FJ. AI Meets the Classroom: When Do Large Language Models Harm Learning? arXiv:2409.09047v2 | https://arxiv.org/abs/2409.09047 | F2, F3, F4, F11
- fan2025 | read in part (arXiv version; publisher PDF refused) | texts/fan.txt | Fan Y et al. Beware of metacognitive laziness. British Journal of Educational Technology (doi 10.1111/bjet.13544); arXiv:2412.09315 | https://arxiv.org/abs/2412.09315 | Context. 117 university students: essay scores improved (p = 0.005) but knowledge gain and transfer did not (transfer p = 0.996). "Metacognitive laziness" is the authors' reading of process traces, not a measured loss.
- wang2024copilot | read in part | texts/tutorcopilot.txt | Wang RE, Ribeiro AT, Robinson CD, Loeb S, Demszky D. Tutor CoPilot. arXiv:2410.03017v3 | https://arxiv.org/abs/2410.03017 | Person-opposite question: exit tickets +4 pp, but end-of-year test scores showed no significant gain.
- dang2026 | read in part (sections 1-4, Table 1) | texts/cheapanswers.txt | Dang H-A, Behrman J (2026). From cheap answers to lasting learning. GLO Discussion Paper 1861 | https://hdl.handle.net/10419/344474 | Map of RCTs; F9, F10
- wangfan_retraction | read in full | texts/retraction.txt | Retraction Note, Wang J & Fan W meta-analysis. Humanities and Social Sciences Communications (2026) 13:528 | https://doi.org/10.1057/s41599-026-07310-z | F9
- shen2026 | read in part | texts/shen_tamkin.txt | Shen JH, Tamkin A (2026). How AI Impacts Skill Formation. arXiv:2601.20245v3 (authors affiliated with Anthropic) | https://arxiv.org/abs/2601.20245 | F3
- wu2026 | read in part (Bayesian section not read) | texts/wu_puzzles.txt | Wu S, Belem CG, Fu S, Steyvers M, Smyth P (2026). How AI Assistance Affects Human Skill Development: logic puzzles. HCOMP 2026; arXiv:2608.23543 | https://doi.org/10.1145/3834580.3838741 | F4, F7, Q118
- kosmyna2025 | read in part | texts/kosmyna.txt | Kosmyna N et al. (2025). Your Brain on ChatGPT. arXiv:2506.08872 | https://arxiv.org/abs/2506.08872 | F10
- stankovic2026 | read in part (first three pages) | texts/kosmyna_comment.txt | Stankovic M, Hirche E, Kollatzsch S, Doetsch JN (2026). Commentary on Kosmyna et al. arXiv:2601.00856 | https://arxiv.org/abs/2601.00856 | F10
- pardos2024 | read in part | texts/pardos.txt | Pardos ZA, Bhandari S (2024). ChatGPT-generated help produces learning gains equivalent to human tutor-authored help. PLOS ONE 19(5):e0304013 | https://doi.org/10.1371/journal.pone.0304013 | F6, Q118
- aleven2016 | read in part | texts/aleven2016.txt | Aleven V, Roll I, McLaren BM, Koedinger KR (2016). Help Helps, But Only So Much. IJAIED 26:205-223 | https://doi.org/10.1007/s40593-015-0089-1 | F5, Q118
- kontorovich2026 | read in part | texts/offload_math.txt | Kontorovich I, Wallach MN (2026). What the submission does not show. arXiv:2610.31335 (preprint) | https://arxiv.org/abs/2610.31335 | F3
- maier2026 | read in part | texts/deskilling.txt | Maier S, Schwabe K, Schneider M, Feuerriegel S (2026). Designing Against Deskilling. arXiv:2609.20143v1 | https://arxiv.org/abs/2609.20143 | F2, F7, Q118
- contractor2026 | read in part (incl. Appendix B.7 pool) | texts/contractor.txt | Contractor Z, Reyes G (2026). Experimental Evidence on the Learning Impact of Generative AI. arXiv:2607.08849v2 | https://arxiv.org/abs/2607.08849 | F2, F3, F4
- eedi2025 | read in part | texts/eedi.txt | LearnLM Team, Google & Eedi (2025). AI tutoring can safely and effectively support students: an exploratory RCT in UK classrooms. arXiv:2512.23633 | https://arxiv.org/abs/2512.23633 | F5, Q118, person opposite
- fischer2025 | read in part | texts/fischer.txt | Fischer M, Rau HA, Rilke RM (2025). AI Tutoring Enhances Student Learning Without Crowding Out Reading Effort. IZA DP 18338 | https://docs.iza.org/dp18338.pdf | F2, F8, F11
- deng2025 | abstract only | - | Deng R et al. Does ChatGPT enhance student learning? Computers & Education, article 105224 (2024 online) | https://doi.org/10.1016/j.compedu.2024.105224 | F9
- bartos2025 | abstract only | - | Bartos F, Martinkova P, Wagenmakers E-J (2025). Adjusting for Publication Bias Reveals No Evidence for the Effect of ChatGPT... PsyArXiv | https://doi.org/10.31234/osf.io/8vs32_v1 | F9
- wu2026meta | abstract only | - | Wu X et al. (2026). ChatGPT's impact on student learning outcomes: meta-analysis of 35 experimental studies. HSSC | https://doi.org/10.1057/s41599-026-07019-z | F9
- darvishi2024 | abstract only | - | Darvishi A et al. Impact of AI assistance on student agency. Computers & Education, article 104967 | https://doi.org/10.1016/j.compedu.2023.104967 | F10
- stadler2024 | abstract only | - | Stadler MJ, Bannert M, Sailer M (2024). Cognitive ease at a cost. Computers in Human Behavior, article 108386 | https://doi.org/10.1016/j.chb.2024.108386 | Context: 91 university students; ChatGPT lowered cognitive load but produced weaker reasoning than search.
- lee2025chi | abstract only | - | Lee H-P, Sarkar A, Tankelevitch L, Drosos I, Rintel S, et al. (2025). Impact of GenAI on critical thinking. CHI 2025 | https://doi.org/10.1145/3706598.3713778 | Context: survey of 319 knowledge workers; self-report and cross-sectional.
- kapoor2026 | abstract only | - | Kapoor A, Denny P, Porter L, MacNeil S, Diaz M (2026). AI TAs with Optional Guardrails. ACE '26 | https://doi.org/10.1145/3786228.3786233 | F8
- kumar2025 | search snippet only, plus Contractor & Reyes's account; owner to fetch | - | Kumar H, Rothschild DM, Goldstein DG, Hofman JM (2025). Math education with large language models: Peril or promise? AIED 2025 | https://papers.ssrn.com/abstract=4641653 | F6
- kreijkes2026 | known only from another source's account (Dang & Behrman; Contractor & Reyes); owner to fetch | - | Kreijkes P et al. (2026). Effects of LLM use and note-taking on reading comprehension and memory. Computers & Education 243:105514 | - | Contrary note: note-taking beat LLM use by 0.44 SD on retention three days later (secondary account).
- fesler2026 | known only from another source's account | - | Fesler L, Martinez J, Agnew C, Loeb S (2026). The Evidence Base on AI in K-12: A 2026 Review. SCALE, Stanford | - | Context
- desimone2025_henkel2024 | known only from another source's account | - | De Simone M et al. (2025) World Bank PRWP 11125 (Nigeria); Henkel O et al. (2024) Rori, Ghana | https://doi.org/10.1596/1813-9450-11125 | Leads located but not read. School pupils in low-income settings; low relevance.
## person_opposite
What the person opposite does, in this material:
- **Tutors** ask probing questions, set the pace, give social and emotional nuance, and avoid handing over answers.
- **Human experts** (Fan) prompt the learner to orient and evaluate.
- **Graders** judge rubric-scored work independently.
- **Teachers** write per-problem solutions and lists of common mistakes in advance (Bastani's GPT Tutor; Kestin).

Where AI stands in, and the evidence:
- **Drafting tutor messages under a person.** Supervised LearnLM had 76.4% of its drafts approved with zero or minimal edits and made 0.1% factual errors (school pupils). The supervising humans still did the pacing (44.3% of edits) and the emotional judgement.
- **Coaching the human tutor.** Tutor CoPilot made exit tickets 4 pp more likely to be passed; end-of-year scores did not move.
- **Replacing the tutor outright.** Guarded or structured tutors equalled or beat a class (Kestin, undergraduates) or matched the no-AI control (Bastani). Every one of them relied on solutions written by a person beforehand.
- **Replacing the hint author.** ChatGPT hints matched human-written ones once checked (Pardos).
- **Monitoring help-seeking.** LLM-generated metacognitive feedback modestly improved how learners regulated their help use (Maier).

What no study tested:
- An AI opposite a solitary adult on proofs.
- An AI judging proofs (other clusters cover this).

Our own inference: for a learner with no teacher, the parts AI has been shown to take over are those that can be prepared from a stored solution. Pacing, encouragement and judging unforeseen work remain unshown.
## not_found_and_flags
Not found or not read:
- **Kumar et al. 2025** (AIED): only a search snippet was seen. Owner to fetch; it is central to P3.
- **Kreijkes et al. 2026** (retention three days later) and **Bassner et al. 2026** (scaffolded tutor no better than ChatGPT on an unassisted test): known only from secondary accounts. Owner to fetch.
- **De Simone 2025, Henkel 2024 and the LearnLM Sierra Leone 2026 trial:** secondary accounts only; school pupils in low-income settings, low relevance.
- **Stadler, Lee, Darvishi and Deng:** abstracts only.
- **Fan:** read as the arXiv version, because the publisher PDF was refused.
- **Bastani PNAS:** the PMC copy hit a bot challenge, so the main text was read via the Europe PMC full-text API. The SI was not read.

Flags:
- **Conflicts of interest.** Shen & Tamkin are Anthropic-affiliated (the maker of the model writing this report), and their finding runs against AI use. Eedi/LearnLM is authored by Google, which makes the model tested.
- **Weak statistics.** Wu and Maier report one-sided p-values, and their key confidence intervals touch the null.
- **Pardos pre-test imbalance.** The ChatGPT arm started lower, so its gain may be inflated.
- **Kestin's 0.63 SD** comes from a regression that adjusts for time on task, which the AI itself changed.
- **Withdrawn meta-analysis.** The Wang & Fan 2025 meta-analysis is retracted; do not cite g = 0.87.
- **Who was studied.** Nearly every study lasts one session or one week. None concerns proof-writing by adults over months, except one observational study of 23 linear-algebra undergraduates.

Counters:
- Web searches: 1 (standard).
- API queries: about 40 (OpenAlex about 31, arXiv 6, Europe PMC 3).
- Refused downloads: 3 (PNAS 403, Wiley 403, PMC reCAPTCHA).
- Failed downloads: 1 (OSF returned HTML).
## left_out
- **Tutor CoPilot effect sizes.** Low relevance to a platform with no human tutors.
- **Kestin as a stand-alone finding.** Folded into Q118 and the evidence against P3.
- **Fan's process-mining detail.** \"Metacognitive laziness\" is an interpretive label from process traces, not a measured learning outcome.
- **Kosmyna's EEG claims.** Underpowered and contested.
- **Lee et al.** A self-report survey of knowledge workers that changes no design decision.
- **De Simone, Henkel, Sierra Leone and Khanmigo trials.** School pupils in low-income settings; the effects of the whole programmes cannot be separated from the AI's own contribution.
- **Stadler.** A single-task study that only replicates what other studies already show.
## ideas_not_considered
1. **The last rung of a hint ladder is the next step of the stored proof together with a prompt to explain it.** Self-explaining bottom-out hints is what makes them teach, and learners rarely do it unprompted (Aleven). This makes Q118 options (a) and (b) a single design.
2. **Use AI to explain, never to write.** Allow an AI held to the library's own units that may explain concepts but never produces proof text. Evidence for explanation-only use comes from Fischer's textbook-grounded tutor and from augmentation-type use (Contractor, Lehmann). This tests P3 as a cost rule rather than a learning rule.
3. **Tag every profile event as assisted or unassisted, and let only a later unaided attempt count as evidence.** Supported by Wu and Bastani; our own inference.
4. **Show the learner how they used help** after each item, without scores (Maier). This fits P1 better than costs or points, and better than nothing.
5. **Unscheduled delayed probes for unassisted retention** as the profile's main evidence, since short assisted gains mislead.
6. **Do not force learners to wait for help, and do not hide the full proof.** Forced waiting did worse in Fischer, and hidden solutions get bypassed (Kapoor). Make the full proof visible but record that it was seen.
7. **Pre-generate help with AI, check it, and measure its error rate per kind of unit before learners see it** (32% failed before mitigation in Pardos).
## search_log
Lead checks:
- Every named lead was checked through the OpenAlex search API.
- arXiv API: Kumar, LearnLM and Kreijkes title searches. LearnLM/Eedi was found; Kumar and Kreijkes were not on arXiv.
- Europe PMC: full text of Bastani and its correction.
- Crossref: not used.
- One WebSearch, for the Kumar abstract.

How new sources were found:
- Contractor & Reyes's Appendix B.7 supplied the list of 14 RCTs with unassisted outcomes.
- The Dang & Behrman 2026 review supplied pointers to 2025-26 RCTs and to the Wang & Fan retraction.
- Maier's reference list supplied the guardrail-evasion lead (Kapoor) and Kumar's DOI.
- An OpenAlex search for \"How AI assistance affects skill formation\" surfaced Wu et al. (logic puzzles).
- An OpenAlex search for \"cognitive ease\" surfaced Kontorovich & Wallach and Maier et al.

Downloads:
- arXiv: Lehmann, Fan, Tutor CoPilot, Shen, Kosmyna and the comment on it, Wu, Kontorovich, Maier, Contractor, Eedi.
- Publisher or repository sites: Kestin (Nature), Pardos (PLOS), Aleven (Springer), Fischer (IZA), Dang (EconStor), the retraction note (Nature).

Refused: PNAS, Wiley, PMC. Failed: OSF.

######## 3: AI as judge of learner work (Q93, Q94, Q95, Q96, Q97, Q116, Q126, Q127, Q160). Notes: /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c3/notes.md ; manifest: .../sweep/c3/manifest.tsv ; texts: .../sweep/c3/texts/

### F1: On real undergraduate proof work, LLM judges agreed with human graders far less than the graders agreed with each other, and they erred toward harshness. They penalised skipped steps that the course's conventions allowed, and approaches that differed from the reference solution.
- nums: S1 Table 1, solution quality, pooled: 'GTA-UTA 86.67% [77, 95]  GTA-LLM 67.33% [47, 83]  UTA-LLM 62.67% [42, 78]'. Subproblem E: '93.33% ... 33.33% [20, 47]'. S1 p.4: 'if a student skips a few logical steps ... the LLM would assign a lower rubric item even if the logical skips align with conventions taught in the course'; 'assigns lower rubric items if the student's approach differs significantly'. S2 Table IV: average question-level Pearson 0.14-0.56, exact agreement 0.12-0.22. S2 VI.B.4: 'At the total-score level, exact agreement is near zero'.
- design: S1: case study, 30 student submissions, one proof question with 5 parts, one undergraduate CS-theory course, one o3-mini pipeline (2 passes plus a selector), rubric and instructor solution in the prompt. S2: one discrete-maths exam, n=28, six LLMs under a strict and a liberal prompt, compared with a single human grading. Undergraduates. No randomisation.
- kind: observation | hyp: H20, H22, P3. Against H20 if 'the system checks it' means an autonomous verdict. | against: S18: per-item models trained on 300-1600 labelled student proofs matched the local labels at about 90%, better than outside TAs (86.6%). Narrow induction items, and the model runs when the learner acts.
- decision: Whether a machine verdict on a typed proof may write to the profile (H22) or only produce feedback; Q93 options (a) and (e).
- src: S1, S2 | conf: moderate on direction, low on size (two small single-course studies)

### F2: The direction of a judge's error is not a fixed property. Judges were lenient on LLM-written proofs and on handwritten physics, and harsh on student work under strict prompts. The direction moves with the prompt policy, the presence of a marking scheme, the domain and the model.
- nums: S3 Fig 5 (accuracy / leniency / harshness): 'GPT 5.2 Pro 81.8% 38.0% 8.8%', 'Llama 4 Maverick 74.2% 74.8% 2.5%'. S3: 'more lenient in discrete domains while being more punitive in continuous analysis'; Complex Analysis 'DeepSeek-V3 (-0.14) and Grok 4 (-0.15) are significantly harsher'. S4 Table 1, o3: REF+MS 'Bias -0.008' vs NONE 'Bias 0.924'. S2: the liberal prompt lowered MAE for every model, but 'A liberal prompt can over-award credit'. S8: 'In RI, D was positive in all four total-score comparisons'.
- design: S3: 272 university proof problems, more than 1,300 LLM-written proofs, 48 PhD-level graders (2 per problem, third adjudicates), 7 judges. S4: 435 LLM proofs, olympiad and Putnam, graded by 5 olympiad-level experts. S10: 48 seeded-flaw USAMO proofs, 2 experts, 20 judges. S8: 520 handwritten physics submissions (olympiad pupils and one university QM exam). None of S3, S4 or S10 contains learners' proofs. Carrying their rates over to learners is our own inference.
- kind: observation (benchmarks plus course studies); the comparison across studies is our own inference | hyp: H20, H22, P3 | against: S4 found over-crediting (10.8%) and under-crediting (12.2%) at similar rates for its best grader.
- decision: Q160: tuning cannot be borrowed from published results. Error must be measured on this library's items, with learner-like proofs.
- src: S3, S4, S8, S10, S1, S2, S7 | conf: moderate

### F3: A marking scheme and reference solution written for each item is the largest lever under the designer's control. Without them, judges over-score weak proofs and proof-level accuracy is about 50% over four classes. Rubric wording beyond that has little effect for strong judges. The scheme can be prepared when the unit is made.
- nums: S4: 'For low-quality proofs (scored 0-2), the no-context evaluator over-scores by an average of 1.7 points'. S9 IMO-GradingBench, no reference: 'o3 54.0%' accuracy over 4 categories. S10: 'LLM performance collapses to a maximum of 0.53 in the Blind setting' (QWK; experts 0.76). S3 rubric ablation: 'r = 0.69, MAE = 0.13' vs 'r = 0.67, MAE = 0.14' ('Rubric Insensitivity'). S17 Table 4: 'Default 14/20  CoT 6/20  Reference 3/20'.
- design: Same benchmarks as F2. LLM-written proofs, expert graders. S17: older chat models on 10 maths questions.
- kind: observation (benchmarks of LLM-written proofs) | hyp: P3 (supports spending AI when a unit is made), H10, Q71 | against: S5: for binary judging, giving the reference solution 'does little to improve error detection' (GPT-5 89.3 to 89.0). S4: accuracy degrades if the judge's scheme differs from the one the humans used.
- decision: What an item must carry when it is authored (criteria, a reference proof, accepted alternatives) for any judge to be usable. Bears on Q93 (b).
- src: S4, S9, S10, S3, S17 | conf: moderate

### F4: Neither agreement between repeated passes nor the model's self-reported confidence certifies a verdict. Passes agree while sharing a fixed bias, and high-confidence verdicts still leak large errors. A trust threshold can be set with a stated agreement level only by calibrating it against expert labels from the same distribution.
- nums: S10 J.2: 'The 16 CoT samples agree with each other on 38 of 48 datapoints, so voting cannot denoise a structural bias'; 'CoT is consistently optimistic (mean signed error +1.383 grade points)'. S8: 'Accepting every high-confidence part with no review flag would have accepted 1724 parts; 87 of these still differed from the official human score by more than one point'; but MAD 'OE1 RII ... 6.0% for high-confidence parts and 17.0% for medium- or low-confidence'. S7: 'outliers with very low AI-points remain even at high confidence thresholds; these are due to OCR issues'. S16: guarantee 'P(fLM(x) = yhuman | cLM(x) >= λ) >= 1 - α' using '|Dcal| = 500'; it assumes Dcal is 'sampled i.i.d.'. S4: ensembling 'reduces RMSE by ~0.06 (1.225->1.169)'.
- design: S10: App. J.2, one backbone (Gemini-3-Pro-Think), 48 seeded USAMO proofs. S8: 1,898 olympiad question parts. S7: 252 ETH engineering undergraduates, 10 passes each. S16: chat-preference data, not maths.
- kind: observation plus one method result. Applying the method to proofs is our own inference. | hyp: H20, H22, P2 | against: S8 and S16: confidence does separate easier from harder cases. It works as triage. S16's guarantee bounds agreement with human labels, not false acceptance, and was not tested on proofs.
- decision: Q94: option (b), 'two passes agree, else unjudged', fails as stated. The design needs an expert-labelled calibration set of learner-like proofs per item family, and the abstention rate must be measured rather than assumed.
- src: S10, S8, S7, S16, S4 | conf: moderate

### F5: Judges can be manipulated. Content-free answers ('Thought process:', ':') draw false passes from reference-based judges. Judges reward LaTeX density, text that mirrors the rubric, plausible symbols and confident final answers, and they are misled by the answer they read.
- nums: S6 Table 1, overall average | worst false-positive rate: GPT-4o '14.6 | 53.6', GPT-o1 '6.0 | 37.3', Claude-4 '12.4 | 57.7'. S3: 'Qwen 2.5 Max and Llama 4 Maverick correlate positively with LATEX density (r = 0.169 and r = 0.157, p < 10-4), whereas GPT-5.2 Pro does not'. S4: over-scoring 'rewards solutions that mirror rubric structure'. S8 Table VII: 'Awarding credit too easily ... plausible symbols'. S17: GPT-4 'was misled by the provided answers'.
- design: S6: final-answer benchmarks (GSM8K, MATH, AIME), not proofs, no learners. The other sources as above.
- kind: controlled manipulation of inputs (S6); observation (S3, S4, S8, S17) | hyp: H22, P2, H25 | against: S6: a model fine-tuned on these attacks reached 'near 0% FPR', but only on known attack families. S3 found 'negligible same-family self-preference'.
- decision: Whether any live judge that writes to the profile needs adversarial tests (master keys, seeded flaws) and checks that a submission is not pasted model output. Q93, Q160.
- src: S6, S3, S4, S8, S17 | conf: moderate that the risk exists; low on rates for proofs

### F6: Self-judging is worse. Most models judge their own proofs less accurately than other models' proofs.
- nums: S5 Table 3: 'all models except QWEN3-235B-A22B perform worse when judging their own proofs'; o3 judging o3 '76.9' vs Gemini judging o3 '91.6'. S4: 'GEMINI and R1 exhibit a tendency to overscore their own responses'.
- design: Competition proofs written by LLMs; expert labels.
- kind: observation | hyp: H8, H10, P3, P4 | against: S3: 'negligible same-family self-preference effects (-0.014 to +0.033)'.
- decision: How the library's own proofs are checked when they are made (Q123, Q164): the checker should be a different model family from the writer. This is library-making, not learner judging.
- src: S5, S4 | conf: moderate

### F7: Even experts' verdicts disagree. Whether an omitted step is a gap depends on what the writer may assume. Mathematicians judging a student's proof said the task was underspecified without knowing what the course had established. Benchmarks reach about 90% binary agreement only after writing an explicit omission norm.
- nums: S19: 'they did not know what theorems could be regarded as established in a transition-to-proof course at the time the student wrote the proof. Five participants ultimately decided the proof was not valid but each ... expressed some reservation'. S20 abstract: 'substantial disagreement ... not a single standard of validity'. S5: 'judges agreed on the proof's correctness in 90.4% of cases'; guideline 'Skips over a step that follows without much reasoning' counts as minor. S4: 'within-1-point agreement is 87.5%'. S10: expert 'QWK 0.76'. S18: 'human graders achieve 86.6% agreement with the research team labels'. S3: experts 'often accept implicit steps in standard contour integrations'.
- design: S19: 8 mathematicians, think-aloud. S20: 109 research mathematicians, abstract only. S5: 13 IMO-level judges. S18: 9 TAs from 4 institutions. S3: PhD-level graders.
- kind: expert testimony and observation | hyp: H1, H6, H20, H22 | against: none found
- decision: Q116: the omission norm must be written per item or per learner record, and logged. Option (d), a norm that moves with the learner, matches what experts reported doing. The judge's ground truth inherits this disagreement (Q160).
- src: S19, S20, S5, S4, S10, S18, S3 | conf: moderate (S20 numbers not seen)

### F8: Rule-based and formal checkers do not accept false proofs, but they reject correct ones on form, and some learners stop submitting after a rejection. Computer-algebra equality is both too strong and too weak for what teachers want to accept.
- nums: S21: 'it is not possible to write false or nonsensical proof texts that are accepted'; '184 attempted solutions, 104, or about 57%, were reported by the system as correct, while an additional 29, or about 16% were flagged as having minor mistakes but might have been considered correct by a human corrector'; 'students ... did not submit their work after the system had reported it as incorrect'. S14: '=CAS is simultaneously too strong and too weak'. S11: 'Waterproof users might not perceive Waterproof hints or error messages as feedback'.
- design: S21: Diproche, 228 first-semester students (future teachers), 28 teams analysed, no control. S14: theory, STACK-style CAS marking.
- kind: observation (S21), expert analysis (S14) | hyp: H19, H22, P3, P4 | against: S21's authors read the 16% as small: 'sufficiently natural'.
- decision: Q126: even deterministic checks need a recourse path and a 'rejected on form' state distinct from 'wrong'. Q93 (c).
- src: S21, S14, S11 | conf: moderate

### F9: Structured or formal proof entry by learners is feasible for elementary material. It goes with more explicit paper proofs (weak, self-selected evidence), but uptake fades when it is voluntary. A Lean-accepted proof certifies the proof, not understanding: learners guess tactics, and automation hides steps.
- nums: S11 Table 3: 'Number of Waterproof exercises 0.189 0.113 57.1 1.669 0.101'; Table 4 '∃-intro 2.31 1.41 1.48'; 'Very few students continued using Waterproof after this'. S12: '(F (1, 154) = 9.60, p = 0.002, partial η2 = 0.06)'; 'the number of students who attended the LEAN workshops regularly was very small'. S13: 'It feels like sort of cheating in some ways that you don't fully show that you've understood the proofs'. S15: verifier diagnosis correctness 'Fgt = 94.3%' vs zero-shot 8B model '25.3%'.
- design: S11: Utrecht first-years, 16 active users vs 46 controls, self-selected. S12: 18 Lean users vs 139 others at a selective UK university; 36 proofs analysed. S13: 2 undergraduates. All undergraduates.
- kind: quasi-experiment (S11), observation (S12, S21), case study n=2 (S13) | hyp: H20, H10, P5, P8 | against: S11: the grade effect was not significant.
- decision: Q127: Lean or a controlled language as an optional channel (b) or a taught strand (c), and what a formally checked submission may claim in the profile.
- src: S11, S12, S13, S21, S15 | conf: low

### F10: Handwritten work is now read well enough to grade physics at scale with 2026 models, against an OCR bottleneck in 2024. Errors remain in partial credit and in diagrams. There is no direct evidence for handwritten proofs.
- nums: S8: 'Pearson correlations are high in RI (r = 0.91-0.97)'; 'RII increased exact agreement to about 70%'. S7: 'the greatest challenge lies in converting handwritten answers into a machine-readable format'; total 'R2 = 0.46'; pass precision '0.9468' vs recall '0.4972', with the AI pass threshold set by '50% of the best AI-score'.
- design: S8: 10,364 pages, olympiad pupils and 40 university QM students. S7: 252 ETH students, 2024 pipeline. Physics derivations, not proofs.
- kind: observation | hyp: H19, H20 | against: S7's pipeline gave confident zero scores on OCR failures.
- decision: Q96: whether a photographed handwritten proof is a viable input channel.
- src: S8, S7 | conf: low for proofs

## Verdicts
- Q93 (BLOCKING): answers in part — No study tests a live judge of learners' proofs against expert ground truth at scale. On real undergraduate work, LLM-TA agreement was 63-67% against 87% TA-TA, and the model was harsh on skipped steps and unfamiliar routes (S1). Point agreement was low and exact totals near zero (S2). On LLM-written proofs, the best judges reached about 89% binary accuracy against 90.4% for humans (S5), but leniency on flawed proofs was 38-75% (S3). Judges need a per-item scheme and reference (S4, S9, S10), which fits P3 at authoring time. Verdicts still run when the learner acts, so the H20/P3 conflict stands. Formal and rule entry is sound but rejects about 16% of attempts on form (S21). Several authors conclude the AI should assist or triage, not decide (S1, S2, S8, S9).
- Q94 (BLOCKING): answers in part — Pass agreement does not certify a verdict: 16 samples agreed on 38 of 48 cases while biased +1.38 points (S10, one backbone). Self-reported confidence separates error rates but leaked 87 of 1,724 accepted parts off by more than 1 point (S8). Low pass-to-pass spread excluded noisy cases but not systematic OCR errors (S7). A calibrated abstention threshold gives a stated agreement with human labels, under an i.i.d. assumption, using about 400-500 labelled items (S16, not tested on maths). Implication (our own inference): a labelled calibration set of learner-like proofs per item family, with the coverage measured.
- Q95 (BLOCKING): answers in part — One targeted web search found no study that classifies the technique of a learner's proof. Indirect evidence only: mathematicians first identify 'the proof technique being employed' when validating a proof (S19). With structured entry, a symbolic verifier names the rule a step applies, while a zero-shot 8B model's macro-F1 was 0.191 (S15). Nothing addresses a named but unexecuted 'usual argument' directly. S4 and S10 show judges mistake fatal gaps for minor ones.
- Q96: answers in part — Physics only. In 2026, handwritten grading correlated r = 0.91-0.97 with moderated scores (S8). In 2024, OCR was the bottleneck (S7). S8 cites calculus and university-maths handwriting studies, known only from its account. Structured steps are feasible (S11, S21), but many users dropped out. No evidence on typed entry with symbol shortcuts.
- Q97: does not bear — No source matched learner text to the nearest stored proof. Indirect: judges penalise departures from the reference solution (S1, S9), so anchoring on a nearest proof carries a known false-fail risk (our own inference).
- Q116: answers in part — Experts' verdicts on omitted steps depend on what the writer may assume (S19). Mathematicians hold different standards (S20, abstract only). High agreement came only with a written omission norm (S5) or with calibration on the same rubric: same-university TAs did better than outside TAs (S18). Experts accept implicit steps in a field where judges penalise them (S3). Supports options (c) and (d), with the norm logged.
- Q126: answers in part — Rule checkers reject correct answers: about 16% of attempts were flagged although a human might accept them, and some students stopped submitting (S21). CAS equality is 'too strong and too weak' (S14). The AI rejected more than half of passing exams under a relative threshold (S7). Recourse in these courses was human: tutors (S21), regrade requests and examiner review (S8). No study of the recourse design itself.
- Q127: answers in part — Lean or controlled-language entry gives a sound check (S21) and is associated with more explicit paper proofs (S11, S12: weak, self-selected). Uptake fades when voluntary (S11), and learners guess tactics or let automation hide steps (S13). No evidence on the hours Lean costs, or on Lean as a judging channel beyond elementary topics.
- Q160: answers in part — Error direction depends on the author of the proof, the prompt, the scheme, the domain and the model: harsh on student work (S1, S2 strict, S7), lenient on LLM proofs (S3, S4 without context, S10) and on physics (S8). A seeded-flaw set with 2 expert labels is feasible and exposed over-grading (S10: 48 items, expert QWK 0.76, models below 0.70). Supports option (c), measured on this library's items. Option (b), tuning to human graders, is undermined because the graders' norm is local (S18, S19).
## Sources
- S1 | read in full | sweep/c3/texts/2602.23635.txt | Mahinpei, Druchyna, Horta Ribeiro 2026. When LLMs Help - and Hurt - Teaching Assistants in Proof-Based Courses. arXiv:2602.23635 | https://arxiv.org/abs/2602.23635 | F1, Q93, Q116
- S2 | read in full | sweep/c3/texts/2607.01247.txt | Sapkota, Murshed 2026. LLMs as Teaching Assistants for Mathematics Exam Grading. arXiv:2607.01247 | https://arxiv.org/abs/2607.01247 | F1, F2
- S3 | read in part (main text; appendix searched) | sweep/c3/texts/2602.20629.txt | Gonzalez et al. 2026. QEDBench. ICML 2026; arXiv:2602.20629 | https://arxiv.org/abs/2602.20629 | F2, F3, F5, F7
- S4 | read in part (sections 1-4) | sweep/c3/texts/2510.13888.txt | Ma et al. 2025. Reliable Fine-Grained Evaluation of Natural Language Math Proofs (ProofBench). ICLR 2026; arXiv:2510.13888 | https://arxiv.org/abs/2510.13888 | F2, F3, F4, F6
- S5 | read in part (sections 1-6, App. C.4, H) | sweep/c3/texts/2506.21621.txt | Dekoninck et al. 2025. The Open Proof Corpus. ICLR 2026; arXiv:2506.21621 | https://arxiv.org/abs/2506.21621 | F6, F7, Q93
- S6 | read in part (sections 1-3.3.1, Table 1) | sweep/c3/texts/2507.08794.txt | Zhao et al. 2025. One Token to Fool LLM-as-a-Judge. arXiv:2507.08794 | https://arxiv.org/abs/2507.08794 | F5
- S7 | read in part (abstract, secs I-II, V.A-B, V.E-F, VII-VIII) | sweep/c3/texts/2406.17859.txt | Kortemeyer, Nöhl, Onishchuk 2024. Grading Assistance for a Handwritten Thermodynamics Exam using AI. arXiv:2406.17859 | https://arxiv.org/abs/2406.17859 | F4, F10, Q126
- S8 | read in part (abstract, secs I-III.C, IV Table VII, V.B, VI) | sweep/c3/texts/2608.20521.txt | Pathak et al. 2026. Large Scale AI Grading of Handwritten Physics Assessments. arXiv:2608.20521 | https://arxiv.org/abs/2608.20521 | F2, F4, F10
- S9 | read in part (sections 3-5) | sweep/c3/texts/2511.01846.txt | Luong et al. 2025. Towards Robust Mathematical Reasoning (IMO-Bench). arXiv:2511.01846 | https://arxiv.org/abs/2511.01846 | F3; model-level vs proof-level agreement
- S10 | read in part (sections 1-6.2; App. B, J.2) | sweep/c3/texts/2610.36767.txt | Ospanov et al. 2026. Can LLMs Reliably Grade Olympiad Proofs? (Trojan-Bench). arXiv:2610.36767 | https://arxiv.org/abs/2610.36767 | F2, F3, F4, Q160
- S11 | read in full (main text; appendices not read) | sweep/c3/texts/2606.26809.txt | Otte, Bos, Commelin, Portegies 2026. The Educational Proof Assistant Waterproof in an Introductory Proof Course. arXiv:2606.26809 | https://arxiv.org/abs/2606.26809 | F9, Q127
- S12 | read in part (abstract, method, findings, discussion) | sweep/c3/texts/thoma2021.txt | Thoma, Iannone 2022. Learning about Proof with the Theorem Prover LEAN: the Abundant Numbers Task. IJRUME 8(1):64-93 | https://doi.org/10.1007/s40753-021-00140-1 | F9
- S13 | read in part (abstract, background, interview extracts) | sweep/c3/texts/cheating2025.txt | Iannone, Thoma 2026. 'It Feels Like Sort of Cheating...'. Digital Experiences in Mathematics Education 12:366-392 | https://doi.org/10.1007/s40751-025-00193-w | F9
- S14 | read in part (abstract, sec 1, end of sec 6, sec 7) | sweep/c3/texts/bradford2009.txt | Bradford, Davenport, Sangwin 2009. A Comparison of Equality in Computer Algebra and Correctness in Mathematical Pedagogy. LNCS 5625 | https://purehost.bath.ac.uk/ws/files/335530/RJBJHDCJSv2.pdf | F8, Q126
- S15 | read in part (sections 1-3, 6.1-6.2, App. B) | sweep/c3/texts/2609.22553.txt | Yasir, Mody, Tian, Barnes 2026. Correct Diagnosis, Better Feedback: A Symbolic-Verifier for Faithful LLM Tutoring Feedback in Logic Proofs. arXiv:2609.22553 | https://arxiv.org/abs/2609.22553 | F9, Q95
- S16 | read in part (abstract, sections 1-2.1, setup) | sweep/c3/texts/2407.18370.txt | Jung, Brahman, Choi 2024. Trust or Escalate. arXiv:2407.18370 (ICLR 2025) | https://arxiv.org/abs/2407.18370 | F4, Q94
- S17 | read in part (sections 3.3-3.4) | sweep/c3/texts/2306.05685.txt | Zheng et al. 2023. Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena. arXiv:2306.05685 | https://arxiv.org/abs/2306.05685 | F3, F5
- S18 | read in part (sections 1-4.2; user study skimmed) | sweep/c3/texts/2406.10268.txt | Zhao, Silva, Poulsen 2025. Autograding Mathematical Induction Proofs with NLP. IJAIED; arXiv:2406.10268 | https://arxiv.org/abs/2406.10268 | F1 against, F7, Q116
- S19 | read in part (author manuscript: abstract, sections 4-5.1) | sweep/c3/texts/weber2008.txt | Weber 2008. How Mathematicians Determine if an Argument Is a Valid Proof. JRME 39(4):431-459 | https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2008JRME).pdf | F7, Q116, Q95
- S20 | abstract only (publisher 403; repository copy embargoed): owner to fetch | sweep/c3/texts/dl/inglis_figshare_meta.json | Inglis, Mejia-Ramos, Weber, Alcock 2013. On Mathematicians' Different Standards When Evaluating Elementary Proofs. Topics in Cognitive Science 5(2):270-282 | https://doi.org/10.1111/tops.12019 | F7
- S21 | read in part (sections 1-2, 4, 5.1, start of 5.2) | sweep/c3/texts/diproche2022.txt | Carl, Lorenzen, Schmitz 2022. Natural Language Proof Checking in Introduction to Proof Classes: First Experiences with Diproche. EPTCS 354:59-70; arXiv:2202.08131 | https://arxiv.org/abs/2202.08131 | F8, Q126, Q127
## person_opposite
What the human opposite does in this material:
- TAs use discretion: they accept skipped steps that follow course conventions, read the student's intent, and calibrate severity as errors propagate across subproblems (S1).
- Mathematicians ask what the writer was entitled to assume, so their verdict is relative to the writer (S19).
- Examiners work in pairs: one grades and a second checks. Students can request a regrade or discuss marks (S8).
- Benchmark graders work under a coordinator, follow a written omission norm, may abstain or flag uncertainty (<3%), and have disagreements adjudicated (S5, S3).
- Tutors and teammates help learners act on checker output (S21).

Where the AI stands in:
- It drafts feedback that TAs found useful on submissions with major errors (S1). An LLM summary of issues, with no verdict, helped expert graders find errors (S5, self-reported).
- It is used as a second reader or audit, with confidence flags to triage human review (S8, S2).
- It does not reliably take over the verdict on proofs (S1, S2, S9), the writer-relative norm, adjudication or recourse.
- A formal or rule checker takes over the soundness check only (S21, S11), not the judgement of what counts as acceptable form.

For a learner without a teacher: the evidence supports AI as a formative reader and a sound formal check, but not as the authority on the verdict or the norm (our own inference).
## not_found_and_flags
Not found:
- No study judging learners' proofs at upper-undergraduate level and beyond against an expert panel.
- No study of automatic recognition of proof technique in learners' text (Q95), after one targeted web search.
- No evidence on matching a learner's text to the nearest stored proof (Q97).
- No study of handwritten proofs, as distinct from physics (Q96).
- No empirical study of how learner recourse should be designed (Q126).

Owner to fetch:
- Inglis et al. 2013 full text, for the valid/invalid split (publisher returned 403; repository copy embargoed).
- Iannone and Thoma 2023, IJMEST (403); known only from S13's account.

Not located: Lurch evaluation (Carter and Monks), known only from S21's citation. Sangwin on STACK is covered only by S14, a theory paper with no false-negative rates.

Flags:
- Most of the reliability numbers concern LLM-written proofs (S3, S4, S5, S9, S10). Applying them to learners is our own inference.
- S9's 0.96 correlation is between model averages, not individual proofs.
- S8's second-round gains were tuned on the same submissions; there was no holdout.
- S10's figures '38 of 48' and '+1.38' are for one backbone (App. J.2).
- S15 used a small 8B model.
- S18's grader runs when the learner acts. It lowers cost but does not satisfy P3.
- No controlled study on learners anywhere in this cluster.
## left_out
Left out because they concern AI help or harm, or proof generation, not judging learner work:
- GPTutor (arXiv 2602.18807, 2509.16778), abstract only.
- Ding et al. 2505.13664 (TAs blind-grading GPT solutions), abstract only.
- FaithSieve 2608.26310 and LeanTutor 2601.17473, abstract only: formal grounding of judgments, not read.
- MA-ProofBench, and the remaining appendix tables of S3, S4 and S10.
## ideas_not_considered
1. Build a seeded-flaw calibration set from the library's own proofs: remove a step, invert a quantifier, leave a named argument unexecuted. Use it to measure false acceptance per item family before any verdict reaches the profile. S10 shows such a set is feasible with 2 expert labels.
2. Separate a soundness check (formal or rule, no AI) from a norm check (written criteria per item, logged), because they fail in different ways (S21, S19).
3. Use AI as a non-verdict issue summariser for the learner, the way S5 used it for graders. This keeps the profile free of machine verdicts.
4. Give 'rejected on form' its own state, distinct from 'wrong' (S21).
5. Check every judge against content-free 'master key' inputs (S6).
## search_log
Web searches: 2 of 8 (Inglis 2013 numbers; automatic proof-technique identification).
arXiv API: 20 calls (title and field searches plus id-list lookups).
OpenAlex: 7. Figshare API: 2.
Refused downloads: 2 (Wiley tops.12019, 403; Taylor & Francis IJMEST, 403). Loughborough repository copy of Inglis 2013 is embargoed (empty response). No other failed downloads.
Downloaded and extracted 21 papers to sweep/c3/texts/dl and texts/*.txt, with pdftotext; no Python was run on the downloads.

######## 4: Trust in library content and labels (how the library is made and trusted when AI writes and checks it, and what learners believe from labels). Notes: /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/notes.md ; manifest: /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/manifest.tsv (use SYNTHESIS v2 and CORRECTIONS sections; earlier F1-F4 superseded)

### F1: A kernel-checked formal statement often does not say what its prose says. Defects survive in widely used Lean benchmarks, so 'machine-checked' certifies the formal claim only, not its match to the text.
- nums: S2 App H p.30: 'approximately 40% of formal statements across both sets contained an error' (miniF2F; includes simplifications). S2 p.5: 'a total of 16 problems ... that do not have a solution'. S1 p.1: '4,833 findings, including 398 mechanically certified issues'. Table 4 p.7 breakdown: ProverBench Axiom 199, certified counterexamples 79 in total; forks are counted repeatedly, so this is NOT a rate. S3 p.8 (low weight, workshop paper): 'baseline drift rate is 19.4%'.
- design: Corpus audits; no human subjects. S2 is a Lean-expert audit of 488 miniF2F statements. S1 runs static checkers over ~10,318 items across 13 variants. S3 uses a mostly synthetic drift benchmark plus a 384-pair wild split.
- kind: observation | hyp: H10, P4, P8; Q99, Q101 | against: None against the finding. How the audited sets were authored (human vs LLM) is not established in the texts read; S1 p.8 says most benchmarks are autoformalised.
- decision: Whether P4's 'machine-checked' may be shown as covering the prose statement. A separate statement-fidelity state or check is needed (Q99 option d: name the gap).
- src: S2, S1, S3 | conf: high that defects are common; the rate is uncertain and benchmark-specific

### F2: Back-translation and LLM-judge fidelity checks are unreliable as a gate. They depart from Lean experts by up to about 30-35 points in either direction, catch only part of the controlled drifts, and are weakest on formalisation errors. They are usable only as high-recall triage before a human.
- nums: S2 Table 2 p.6, at @128: 'Herald's automated judge 97.5%' vs 'Human 62.7%'. These may not be the same outputs: per p.7, humans judged only the first compiling translation. S2 Table 3 p.7, same outputs at @1: Kimina 'LLM 58.6%' vs 'human 88.1%'. S3 Table 2 p.7: 'Back-translation 0.66 [F1] 0.589 [Det@3%FPR]'. S4 Table 11 p.22: 'GPT-4o 47.50%' on a balanced set. S1 Table 6 p.7: 'Sonnet 4.5 + Thinking 0.30 [prec] 0.82 [rec]'. S1 Table 7 p.7: 'Formalization Error 0.18 0.15' (F1).
- design: Method evaluations against expert labels. Populations are other: olympiad and undergraduate-textbook Lean statements.
- kind: observation | hyp: H10, P3, P4; Q99 option (b) | against: S3 claims its own probe method reaches 89.6% detection at 3% FPR. This is a workshop paper, unreplicated, with synthetic drift.
- decision: Rejects Q99 option (b) as a stand-alone check. Supports static checkers (counterexample, vacuity) plus LLM triage plus human reading of the statement pair.
- src: S2, S3, S4, S1 | conf: moderate-high

### F3: Human experts reading a statement against its formalisation are themselves imperfect and only moderately agree. A single human sign-off on fidelity is a noisy check.
- nums: S4 Table 11 p.22: 'Human Expert 1 83.75%', 'Human Expert 2 77.50%', 'Human Expert 3 77.50%', 'Fleiss' K 0.49'. S4 p.8: 'Each human expert takes approximately 3 hours to review 80 items'. Our own inference: about 2.25 minutes per pair. S3 p.7: 'inter-annotator κ = 0.81'. S1 Table 4 p.7: the human-corrected ProofNet# still has 1 certified issue (original: 5).
- design: S4: Lean experts (text says four, table lists three; inconsistency) on 80 balanced miniF2F items with synthetic misalignments. S3: two experts on 384 pairs.
- kind: observation | hyp: H10, P4; Q99 option (a), Q100 | against: 
- decision: What 'reviewed by a human' can claim for statement fidelity: double review or check-plus-review, and the minutes to budget per statement.
- src: S4, S3, S1 | conf: moderate; small samples

### F4: Human sign-off catches a minority of errors and is itself a sampled check. Mathematicians referee the key places and skip what looks plausible. Experts disagree on validity and on where an error lies.
- nums: S16 abstract: 'reviewers found an average of 2.58 of the nine major errors'. S21 p.4 (PDF): checking 'is typically not done by reading the paper line-by-line. Instead, referees often know where the key places are'. Abstract: peer review 'adds a bit of certainty'. S15 abstract: '109 research-active mathematicians ... substantial disagreement'. S22 Table 2 p.5: three-of-three first-pass agreement on erroneous items 66.7%, 59.4%, 52.8% and 47.8%. S22 p.5: '∼ 30% discard rate'.
- design: S16: RCT of training, 607 BMJ reviewers (other: medical journal reviewers), abstract only. S21: 95 interviews with editors plus more than 100 referee reports (mathematicians). S15: 109 mathematicians, abstract only. S22: doctoral-level annotators on 3,400 competition-maths solutions.
- kind: controlled study (S16) + expert testimony (S21) + observation (S15, S22) | hyp: H8, H10, P4; Q100, Q137, Q116 | against: S21: mathematicians still value review, and errors in important results are found by the community over time.
- decision: Q100: 'reviewed by a human' should record what was checked (which claims and steps) and by whom (declared area). Treat it as a graded, partial claim, not a bare state on the unit. Q137 option (b).
- src: S16, S21, S15, S22 | conf: moderate

### F5: An agent re-reading its own work does not reliably catch its errors and can introduce new ones. Different LLMs share errors, more so when they are stronger or come from the same provider. Judges inflate weaker models.
- nums: S5 Table 3 p.4: GPT-4 GSM8K '95.5' to 'Self-Correct (round 2) ... 89.0'. S5 p.4: 'more likely to modify a correct answer to an incorrect one'. S6 p.1: 'models agree 60% of the time when both models err'. S6 p.4: '0.423 on HuggingFace and 0.6 on Helm'. S6 p.4: 'each judge systematically inflates the accuracy of models that are less accurate than itself'.
- design: Other: model outputs on GSM8K, CommonSenseQA and MMLU-style multiple-choice questions. Not proofs.
- kind: controlled experiment on models (S5); observation (S6) | hyp: H8, P3, P4; Q164, Q123 | against: F6
- decision: Q164 option (b): an agent-review state is weak unless the reviewer differs from the writer. Its catch rate must be calibrated against human labels for each writer-reviewer pair. Q123: unsourced proofs checked only by their author are not checked.
- src: S5, S6 | conf: moderate; transfer to proof review is our own inference

### F6: A different, trained or stronger critic adds real catches. With a human, it finds errors a first human passed and hallucinates less than the critic alone. A strong reasoning critic locates the first error in maths solutions close to expert consensus.
- nums: S7 p.10: 'In 24% of cases contractors indicated that the critique found a problem' (on items a first annotator rated flawless and the critic flagged), vs 'only 6%' for a second human without critique. Denominators differ. S7 p.1: human-machine teams 'catch similar numbers of bugs to LLM critics while hallucinating less'. S22 p.7: 'o1-mini ... 87.9' average F1; 'GPT-4o-0806 ... 61.9'.
- design: S7: other, paid contractors reviewing Python code with inserted bugs. S22: competition-maths solutions with consensus labels; the 30% of items without consensus were discarded (selection bias).
- kind: controlled comparison (S7); observation (S22) | hyp: P4 wording (only a person reviews), H10; Q164 options (c) and (d), Q100 | against: F5; also S22 has 2024 models and excludes the hardest-to-agree items.
- decision: Supports an agent as a filter before human review, or agent reading for the kinds a person rarely reads, with catch rates measured by kind. Goes against P4 naming only a person.
- src: S7, S22 | conf: moderate for code; low-moderate for proofs (our own inference)

### F7: A reviewer shown a machine verdict is exposed to automation bias and complacency, including experts. Training is reported as a mitigator in one review and as ineffective in another.
- nums: S20 abstract: automation bias 'occurs in both naive and expert participants, cannot be prevented by training or instructions'. S19 abstract: 'Of 13 821 retrieved papers, 74 met the inclusion criteria'. Mitigators named include 'training and emphasizing user accountability'.
- design: Other: mostly clinicians and operators; reviews of mixed designs.
- kind: review (abstracts only) | hyp: P4; Q164 option (d), Q100 | against: S19 and S20 disagree on whether training helps.
- decision: If an agent pre-reviews, the human should judge blind before seeing the agent's verdict, or the state should record 'assisted review'. Also, what the filter passed unread should be recorded.
- src: S20, S19 | conf: low-moderate (abstract only)

### F8: A provenance label lowers belief even in true and human-made content. Readers fill an undefined label with its strongest meaning; giving the label a definition weakens its effect. Spillover to unlabelled items was null in this study, while the implied-truth effect (S13) remains unread.
- nums: S12 Study 1: 'reduced sharing and accuracy ratings by.17 points [−0.29, −0.04], P = 0.010 on the 6-point scale'. False labels: '0.56 points'. Human-made headlines labelled as AI: '.12 points'. Study 2: no difference between Strong definition and No definition. Spillover: '(b = 0.04 [−0.04, 0.11], P = 0.34)'.
- design: Two preregistered randomised experiments. Other: adult online panel (Prolific) in the US and UK, N = 4,976, single session, news headlines.
- kind: controlled study | hyp: P4; Q42, Q63 option (d), Q101 | against: No evidence was found on positive labels ('verified', 'reviewed', 'machine-checked') or on whether any label changes how closely readers check.
- decision: Our own inference: each P4 state needs a visible definition of what it claims and who or what did it. Avoid bare provenance labels ('AI-written'). Test whether 'draft' marks make unmarked units look reviewed.
- src: S12, S13 (unread) | conf: moderate for news; transfer to mathematics readers is our own inference

### F9: Naming an authoritative author raises mathematicians' and students' persuasion for heuristic and visual arguments, but not for formal-looking proofs. Authority acts only when the reader is left uncertain.
- nums: Manuscript p.16: Gowers 'a mean difference of 8%'. Littlewood, researchers: 'a mean difference of 17%, t(188)=3.46, p=0.001'. p.21, Polya formal argument: 't(58)=0.003, NS'. Exp 3, p.24: heuristic 't(212.0)=2.75, p=0.007', induction 't(200.8)=1.83, NS'.
- design: Three randomised web experiments: 190 + 71 + 214 research-active mathematicians, and 194 second- and third-year undergraduates (UK). Single session; outcome is self-rated persuasion.
- kind: controlled study | hyp: H8 (against as a fact about readers), P4, H7; Q63, Q101 | against: H8 is contradicted as a description of readers. It may still stand as library policy.
- decision: Our own inference: 'reviewed' or named-source labels will move credence most on heuristics and glosses, which are the least checkable. Put the strongest gate and the clearest state definitions there.
- src: S14 | conf: moderate-high

### F10: Over-reliance is the default. Explanations raise acceptance of wrong AI advice. A 50%-accurate aid halved accuracy on its wrong items. Uncertainty wording and cognitive forcing reduce but do not remove over-reliance. Explanations help only when they make verification cheap.
- nums: S8 abstract: 'explanations increased the chance that humans will accept the AI's recommendation, regardless of its correctness'. S11 p.9 (exploratory): accuracy when the AI was wrong '33.0% in Control vs. 64.7% in No-AI'; uncertainty raised it '43.6% to 52.0%'. S9 abstract: forcing 'significantly reduced overreliance' but drew 'the least favorable subjective ratings'. S10 p.15: 'overreliance decreases with explanations in hard tasks'.
- design: Randomised single sessions. Other: MTurk workers (S8 LSAT, 100 per condition; S9 N = 199; S11 N = 404, medical questions) and Prolific workers (S10 N = 731, mazes).
- kind: controlled studies | hyp: P3, H18, H20, P4, P6; Q42, Q118 | against: S9: people with higher need for cognition benefited more, which may favour this population.
- decision: The learner commits before seeing a machine verdict or an unreviewed proof's status. Unreviewed content carries a first-person hedge. Units link each claim to its check so verification is cheap.
- src: S8, S9, S10, S11 | conf: moderate; transfer to long-term mathematics learners is our own inference

### F11: LLM tagging of items with knowledge components matches author tags only 35-56% of the time. Without a fixed vocabulary it multiplies categories and fits student data worse, so the count of units depends on the tagger. No study was found on tagging proof steps with techniques.
- nums: S17 abstract: 'accurately matched KCs for 56% of Chemistry and 35% of E-Learning MCQs'. Evaluators favoured LLM KCs 'approximately two-thirds of the time'. S18 p.2: '569 KCs from 646 MCQs ... RMSE of 0.4285' vs the expert model's '101 KCs and a RMSE of 0.4206'.
- design: Other: college chemistry and master's-level e-learning multiple-choice questions; three experts per domain; DataShop student responses.
- kind: observation | hyp: H3, H10, P3, P6; Q25 | against: S17: experts preferred the LLM label in most mismatches.
- decision: Q25: fix a closed, versioned technique vocabulary, and measure agreement between two taggers before tags drive profile records.
- src: S17, S18 | conf: moderate for MCQs; nothing for proofs

## Verdicts
- Q25: answers in part — S17 and S18: LLM tags match author tags 35-56% and inflate category counts (569 vs 101). No study was found on tagging proof steps with techniques, nor on agreement between human taggers for that task (web search 2 found nothing).
- Q42: answers in part (our own inference) — S11: hedges reduce acceptance of wrong content. S8 and S10: over-reliance unless verification is cheap. S5 and S6: a check by the author alone is unreliable. Together they support letting an unreviewed proof unlock while flagging it and not making it the default first proof. Owner ruling.
- Q99: answers in part — F1-F3. The kernel does not check fidelity. Back-translation and LLM judges depart from experts by up to ~30 points in either direction and catch about 59% of controlled drifts. Static checkers certify some defects. Human experts are ~80% correct, with kappa 0.49-0.81. No check is shown to be sufficient, so option (d), naming the gap, is supported.
- Q100: answers in part — On what sign-off catches: S16 (2.58 of 9 planted errors), S21 (referees check key places), S15, S22, S4. No source was found on sampling design under scarce reviewers. Our own inference from the rule of three (S24, snippet only): a batch claim needs ~3/p clean random reviews, corrected for reviewer sensitivity.
- Q101: answers in part (our own inference) — S1-S4: machine-checked covers only the formal claim. S21: referees' checks are partial and graded. S12: an undefined label is read in its strongest sense. S14: authority sways the heuristic kinds. Together these favour per-claim records under defined state words, and go against option (c), one word with a different meaning per kind.
- Q123: answers in part (our own inference) — S5: self-checking fails. S6: checks within one model family correlate. S7 and S22: a different, stronger critic adds catches. S11: a mark reduces reliance but leaves part of the risk with the learner. Unsourced proofs need a checker other than their author.
- Q137: answers in part — S21: referee competence is bound to an area, and referees scrutinise outside authors' areas. S15: pure and applied mathematicians judge differently. S7: reviewers miss errors for lack of domain knowledge. Supports option (b), review within declared areas.
- Q164: answers in part — S5 goes against self-review. S6 shows correlated errors (multiple-choice questions). S7 (code) and S22 (competition maths): a different critic adds catches, and a human with the critic hallucinates less. S20: automation bias if the human sees the verdict first. Supports options (c) and (d) with catch rates measured by kind and by writer-reviewer pair.
## Sources
- S1 | read in part (main text pp.1-9; appendices not read) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2606.29493.txt | Ammanamanchi, Bhat, Biderman 2026. Faults in Our Formal Benchmarking. arXiv 2606.29493 (ICML 2026) | https://arxiv.org/abs/2606.29493 | F1 F2 F3
- S2 | read in part (pp.1-7 read; rest grepped) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2511.03108.txt | Ospanov, Farnia, Yousefzadeh 2025. miniF2F-Lean Revisited. NeurIPS 2025; arXiv 2511.03108 | https://arxiv.org/abs/2511.03108 | F1 F2
- S3 | read in part (main text pp.1-8) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2606.16541.txt | Mohammad, Sheikh 2026. The Faithfulness Gap. MusIML workshop @ ICML 2026; arXiv 2606.16541 | https://arxiv.org/abs/2606.16541 | F1 F2 F3 (low weight)
- S4 | read in part (abstract, sec 4.4, Appendix G) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2410.10135.txt | Lu et al. 2024. FormalAlign. arXiv 2410.10135 | https://arxiv.org/abs/2410.10135 | F2 F3
- S5 | read in part (pp.1-7, sections 1-4) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2310.01798.txt | Huang et al. 2024. Large Language Models Cannot Self-Correct Reasoning Yet. ICLR 2024; arXiv 2310.01798 | https://arxiv.org/abs/2310.01798 | F5
- S6 | read in part (pp.1-6, sections 1-5.1) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2506.07962.txt | Kim, Garg, Peng, Garg 2025. Correlated Errors in Large Language Models. ICML 2025; arXiv 2506.07962 | https://arxiv.org/abs/2506.07962 | F5
- S7 | read in part (pp.1-3, 7-10) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2407.00215.txt | McAleese et al. 2024. LLM Critics Help Catch LLM Bugs. arXiv 2407.00215 | https://arxiv.org/abs/2407.00215 | F6
- S8 | read in part (abstract; pp.1-7 for design and n) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2006.14779.txt | Bansal et al. 2021. Does the Whole Exceed its Parts? CHI 2021; arXiv 2006.14779 | https://arxiv.org/abs/2006.14779 | F10
- S9 | read in part (abstract, pp.1-3, results grepped) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2102.09692.txt | Bucinca, Malaya, Gajos 2021. To Trust or to Think. PACM HCI CSCW; arXiv 2102.09692 | https://arxiv.org/abs/2102.09692 | F10
- S10 | read in part (abstract, study 1 results pp.14-16, p.29) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2212.06823.txt | Vasconcelos et al. 2023. Explanations Can Reduce Overreliance on AI Systems During Decision-Making. PACM HCI CSCW1; arXiv 2212.06823 | https://arxiv.org/abs/2212.06823 | F10
- S11 | read in part (abstract, pp.6, 8-9) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2405.00623.txt | Kim, Liao, Vorvoreanu, Ballard, Wortman Vaughan 2024. I'm Not Sure, But... FAccT 2024; arXiv 2405.00623 | https://arxiv.org/abs/2405.00623 | F10
- S12 | read in part (abstract, intro, methods and results of both studies; supplement not read) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/oa/altay2024.txt | Altay, Gilardi 2024. People are skeptical of headlines labeled as AI-generated... PNAS Nexus 3(10):pgae403 | https://doi.org/10.1093/pnasnexus/pgae403 | F8
- S13 | known only from another source's account (S12); download refused 403/429 - owner to fetch | - | Pennycook, Bear, Collins, Rand 2020. The implied truth effect. Management Science 66(11) | https://doi.org/10.1287/mnsc.2019.3478 | F8 (unread lead)
- S14 | read in part (Exp 1-3 methods and results, general discussion and model read; introduction skimmed) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/oa/inglis2009.txt | Inglis, Mejia-Ramos 2009. The Effect of Authority on the Persuasiveness of Mathematical Arguments. Cognition and Instruction 27(1) | https://ndownloader.figshare.com/files/16981283 | F9
- S15 | abstract only (403 publisher; repository embargoed) - owner to fetch | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/abstracts/S15_inglis2013.txt | Inglis, Mejia-Ramos, Weber, Alcock 2013. On Mathematicians' Different Standards When Evaluating Elementary Proofs. Topics in Cognitive Science 5(2) | https://doi.org/10.1111/tops.12019 | F4
- S16 | abstract only (PMC bot challenge) - owner to fetch | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/abstracts/S16_schroter2008.txt | Schroter et al. 2008. What errors do peer reviewers detect... J R Soc Med 101(10) | https://doi.org/10.1258/jrsm.2008.080062 | F4
- S17 | read in part (abstract, sec 3-4.2) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2405.20526.txt | Moore, Schmucker, Mitchell, Stamper 2024. Automated Generation and Tagging of Knowledge Components from MCQs. L@S 2024; arXiv 2405.20526 | https://arxiv.org/abs/2405.20526 | F11
- S18 | read in full | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2511.09935.txt | Wang, Lin, Koedinger 2025. Leveraging LLMs for Identifying Knowledge Components. arXiv 2511.09935 | https://arxiv.org/abs/2511.09935 | F11
- S19 | abstract only | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/abstracts/S19_goddard2012.txt | Goddard, Roudsari, Wyatt 2012. Automation bias: a systematic review. JAMIA 19(1) | https://doi.org/10.1136/amiajnl-2011-000089 | F7
- S20 | abstract only - owner to fetch | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/abstracts/S20_parasuraman2010.txt | Parasuraman, Manzey 2010. Complacency and Bias in Human Use of Automation. Human Factors 52(3) | https://doi.org/10.1177/0018720810376055 | F7
- S21 | read in part (abstract, pp.1-4, 7-15) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/web/greiff.txt | Greiffenhagen 2024. Checking correctness in mathematical peer review. Social Studies of Science 54(2):184-209 | https://ira.lib.polyu.edu.hk/bitstream/10397/106709/1/Greiffenhagen_Checking_Correctness_Mathematical.pdf | F4, Q137
- S22 | read in part (abstract, sec 3, Table 2, results table) | /tmp/claude-0/-home-user-arche/4d8ee8da-0230-5d3b-9baa-c4e7e25eeb17/scratchpad/sweep/c4/texts/arxiv/2412.06559.txt | Zheng et al. (Qwen) 2024. ProcessBench: Identifying Process Errors in Mathematical Reasoning. arXiv 2412.06559 | https://arxiv.org/abs/2412.06559 | F4 F6
- S23 | search snippet only | - | MIT News 2020 report on the implied truth effect | https://news.mit.edu/2020/warning-labels-fake-news-trustworthy-0303 | lead only; numbers not used
- S24 | search snippet only | - | Rule of three (statistics), search results | https://www.statology.org/a-concise-guide-to-the-statistical-rule-of-three/ | Q100 sampling arithmetic (our own inference)
## person_opposite
In this material the person opposite plays five roles.

- **Journal referee (S21):** reads the skeleton, checks the key steps and anything that looks suspicious, skips what seems plausible, and asks the author to fill gaps. The referee writes a graded report ("I did not check everything in detail") and weighs the author's track record in that area. Final acceptance comes from the community using the result over time.
- **Expert annotator or verifier (S2, S4, S22):** judges whether a formal statement matches its prose, or where the first wrong step is. Annotators are about 80% accurate (S4) and need extra annotators to reach consensus on about half of flawed solutions (S22).
- **Code or data reviewer (S7):** writes critiques and catches inserted bugs.
- **Journal peer reviewer (S16):** finds about 29% of planted major errors.
- **Advisor or decision aid (S8-S11):** a source the learner relies on.

The AI can stand in for part of the search, not the verdict.
- A trained critic catches more bugs than contractors, and a human working with the critic hallucinates less than the critic alone (S7, code).
- A strong reasoning critic locates first errors near expert consensus on competition maths (S22).
- LLM judges are poor stand-ins for statement-fidelity review: over-accepting at @128 (S2), at chance on a balanced set (S4), and low-precision triage (S1).
- Self-review fails (S5), and reviewers from the same model family share blind spots (S6).
- A human shown the AI verdict first risks automation bias (S20).

For a learner without a teacher, the learner-side studies (S9, S10, S11) suggest the AI or a stored verdict should not be the opposite party's final word. The learner should commit to a judgement first, and hedges plus cheap verification reduce over-reliance. This is our own inference from crowdworker studies.
## not_found_and_flags
**What was not found**
- No study tests whether positive labels ("verified", "reviewed", "machine-checked") change how closely readers check content (web search 3). All label evidence here is for "AI-generated" on news headlines (S12). F8's reading for P4 is our own inference.
- No study covers sampling designs for scarce reviewers (web search 4 gave only the rule of three, as a snippet). The Q100 sampling arithmetic is our own inference.
- No study covers agreement between taggers when tagging proof steps with techniques (web search 2).

**Sources not read in full: owner to fetch**
- **Implied-truth effect** (Pennycook et al. 2020, S13): download refused (INFORMS 403, MIT DSpace 429). The S23 snippet numbers were not used. S12 found null spillover.
- **Weber & Mejia-Ramos 2011** (Educational Studies in Mathematics, doi 10.1007/s10649-010-9292-z) and their 2013 follow-up: located, no open copy, unread.
- **Inglis et al. 2013** (S15): abstract only. Wiley 403; repository copy embargoed.
- **Schroter 2008** (S16): abstract only. PMC served a bot challenge.
- **Parasuraman & Manzey 2010** (S20) and **Goddard 2012** (S19): abstract only.

**Flags on sources read**
- **S1:** the "398 certified issues" figure counts forks repeatedly and is not a rate; 199 of them are ProverBench axioms. The text gives 399 on p.6 and 398 in Table 4.
- **S1, S2:** whether the audited benchmarks were written by humans or LLMs is not established in the texts read. Reading their defects as misses by human sign-off is our own inference.
- **S2:** the 97.5% vs 62.7% gap may compare different outputs.
- **S3:** workshop paper. Its abstract mislabels the typecheck baseline.
- **S4:** says four experts, lists three.
- **S17:** the 19% outcome counts are internally inconsistent.
- **S10:** pre-registration is shown only for Study 2.
- **S11:** the 33.0% vs 64.7% figures come from an exploratory analysis.

**Population caveat**
- Only S14, S15 and S21 studied mathematicians, and S14 also studied undergraduates.
- Every other learner-side result comes from crowdworkers in single sessions.
- The library-side results concern olympiad or undergraduate-textbook Lean statements, code (S7) and multiple-choice questions (S6).

**Ideas not yet considered**
- Record review as per-claim, graded checks, the way referees grade their reports, with each reviewer's declared area.
- Have the human judge blind before seeing an agent's verdict.
- Calibrate agent catch rates per writer-reviewer pair on seeded flaws.
- Prefer static counterexample and vacuity checkers as cheap certified screens.
- Treat agreement between experts (kappa 0.49-0.81) as the ceiling for any fidelity check.
## left_out
- The CriticGPT Elo and Figure 1 percentages: garbled in extraction.
- The S3 PAC-faithfulness and FGD claims: not relevant to design.
- The S6 hiring-market results.
- The details of Bucinca's need-for-cognition analysis.
- S12's measures of attitudes towards news.
## ideas_not_considered
- **Graded review record:** let "reviewed by a human" record what was checked, as a referee's graded report does. Store per-claim check records, so a unit's state is the sum of its claim records rather than one badge.
- **Blind-first review order:** the human judges before seeing the agent's verdict.
- **Seeded flaws:** measure every checker, human or agent, on planted flaws, and publish its catch rate by kind of unit.
- **Cheap certified screens first:** run static counterexample and vacuity checks before any reading.
- **Define the label words:** each state word carries a definition the learner can open.
- **Gate by checkability:** heuristics and glosses get the strongest gate, because the authority effect operates there.
## search_log
**Web searches:** 4 of 8 used, all in standard mode.
1. Mathematicians' refereeing and checking practice: found S21.
2. Inter-rater reliability for coding proof techniques: nothing relevant.
3. Whether "verified" or fact-check labels reduce scrutiny: no direct study; S23 snippet only.
4. Review sampling and the rule of three: background only (S24).

**API queries:** about 53.
- arXiv: 22
- OpenAlex: about 15
- Europe PMC: 11
- figshare: 4
- DSpace: 1

**Refused:** 6 requests on 5 hosts.
- INFORMS: 403 (Pennycook)
- MIT DSpace: 429, twice
- Wiley: 403 (Inglis 2013)
- OUP: 403 (Altay PDF; full text obtained from Europe PMC instead)
- PMC: reCAPTCHA challenge (Schroter)

**Failed:** 5.
- Europe PMC full text returned 500 for Schroter and for Goddard.
- OSF returned HTML instead of the file.
- The DSpace API response could not be parsed (Parasuraman).
- Inglis 2013 is embargoed in the repository.

**Successful downloads:** 17.
- 14 arXiv PDFs
- Altay & Gilardi full-text XML from Europe PMC
- Inglis 2009 manuscript from figshare
- Greiffenhagen PDF from the PolyU repository

No retries were made with evasion. No project or personal names were used in any query.