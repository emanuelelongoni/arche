# First synthesis (round one)

*Final for round one.* This is the synthesis of round one of the first research wave, written by the orchestrating session (ticket #30). Round one ran from 30 November 2026 17:51 UTC to 1 December 2026 about 01:30 UTC. Only the orchestrating session edits this file. Its working data are in [`round-1-data/`](round-1-data/).

## Summary for the owner

Round one read 18 reports, the scouting report and the first case study, and gave each of the 27 hypotheses and 9 unruled proposals of [the vision statement](../../vision/vision-statement.md) one verdict. **18 were sharpened, 9 met evidence against a clause ('against in part'), 7 are unsettled, and 2 (H26, H27) were not examined**, being out of scope. Confidence is low on 23 items, medium on 11 and high on 2 (the finding that H26 and H27 were not examined).

**Nothing studied the fixed audience**: adults who study proof-based mathematics for years for its own sake. Almost all evidence on learning proof comes from introductory courses, and no controlled proof study runs past about three weeks. Even that null is not exhaustive: distance and open education and self-taught adults were not searched systematically (follow-up 7).

The nine 'against in part' verdicts matter most for the design:

- **H3** (low; craft testimony and mixed trials): an exercise should not name its technique, or where else it appears, before the attempt; the learner may be asked where else it applies before any list is shown.
- **H8** (medium): 'who produced a proof does not matter' fails as a description of how proofs are checked; record and show provenance.
- **H10** and **proposal P4** (medium): a Lean check proves a formal statement, not that it says what the prose says. Each claim needs its own visible state, with 'not checked' explicit.
- **H19** (low): 'can always choose' fails where it covers review, which learners misjudge, and rule-checked proof entry burdens beginners.
- **H20** (medium): 'checks it' holds only for formal or controlled-language entry; whole-proof error rates of prose judges on learners' proofs are unmeasured. Technique recognition is unmeasured on proofs.
- **H22** (medium): no stated confidence for prose proofs judged by a machine or by the learner until those error rates are known.
- **Proposal P2** (low): the learner's work taken at face value overstates; delayed, varied, unaided items are needed. It becomes 'sharpened' if the owner rules such items ordinary work.
- **Proposal P5** (low; one designed theorem): 'exactly one kind' and 'attached to units' broke on the one theorem designed.

**Fields O and P** (abstraction and individual differences) support one rule for every learner, adapted only on present knowledge and only in the amount of help, with no routes by trait, style or prover type. The default order of examples and statements is not evidenced, so it is to be authored and tested. Whether adapting beats a good fixed sequence is open: in three direct comparisons it won once (in less time), tied once and matched once.

**Not considered before.** Together the verdicts may ask for more human or measured checking than one reviewer's budget allows. Calibrated confidence and review scheduling need data pooled across many learners, which a small audience and proposal P1 may not allow. Picture-only explanations would put units out of reach for blind readers, changing the computed paths (H5, H15). That the learner studies alone has never been stated as a hypothesis.

**Stopping test.** 34 of 36 verdicts changed from the untested baseline, and ten follow-ups pass the inclusion test, so the loop continues.

**Next.** Ten follow-ups are issued ([Follow-up questions issued](#follow-up-questions-issued)). Ranks 1 to 4 run before 7 December 2026: field K (engineering), judging proofs, design question R (teacher and peers, #33) and field E (formal knowledge). Ranks 5 to 10 run after that date: fields B, A, I, P and J, and exercises. Twenty-two fetch entries await the owner ([Sources for the owner to fetch](#sources-for-the-owner-to-fetch)).

**Rulings now needed** ([Owner rulings](#owner-rulings-the-round-says-are-needed); 'Q' numbers are the first case study's questions), most of all: what each content state may claim, and whether provenance sets the check standard (H8, H10, proposal P4); the standard of rigour, and H20 against proposal P3 for prose proofs; whether system-chosen delayed items are ordinary work (Q78); whether hidden pooled learner parameters break proposal P1; who writes and who reviews (Q100, Q136, Q137); and what a lock does (Q37, Q38).

Field L, the owner's interview (#29), has not run; it is the only first-hand route to Math Academy's proof courses and should come before round 2.

## Verdict words

Each hypothesis and unruled proposal gets exactly one verdict, so that the next synthesis can compare verdicts mechanically for the stopping test.

| Verdict | Meaning |
|---|---|
| held | The evidence supports it as worded. |
| sharpened | The evidence narrows or specifies it without going against it; the sharpened wording is given. |
| against in part | The evidence goes against a clause or a reading of it; the clause is named. |
| against | The evidence goes against it as worded. |
| unsettled | The evidence points both ways, or what bears on it is too weak to decide. |
| no evidence found | Reports looked for evidence bearing on it and found none. |
| not examined | No report in this round set out to examine it. |

The baseline for round one is the vision statement of 29 November 2026, in which every hypothesis is untested. A verdict other than "not examined" counts as a change.

In this file "the vision statement" is [the vision statement of 29 November 2026](../../vision/vision-statement.md). H1 to H27 are its hypotheses and P1 to P9 its nine proposals "Proposed by Claude, not yet ruled on", numbered in the order it lists them.

## Verdicts at a glance

Counts: sharpened 18, against in part 9, unsettled 7, not examined 2; held, against and no evidence found 0. Confidence: low 23, medium 11, high 2 (the two 'high' rate the finding that the item was not examined, not the item).

| Id | Hypothesis or proposal (short) | Verdict | Confidence | Reports in the basis | Settle by |
|---|---|---|---|---|---|
| [H1](#h1-what-understanding-is) | What understanding is | sharpened | medium | Sc, CS, A, B, C, D, G, H, J, M, O, EX | Owner ruling, research, prototype |
| [H2](#h2-depth-as-concentrated-breadth) | Depth as concentrated breadth | unsettled | low | CS, A, C, D, E, I, O | Owner ruling, then prototype |
| [H3](#h3-techniques-understood-like-theorems) | Techniques understood like theorems | against in part | low | Sc, CS, A, B, C, D, E, F, H, J, M, N, O, EX, R | Prototype, research, owner ruling |
| [H4](#h4-small-units-of-four-kinds-in-clusters) | Small units of four kinds, in clusters | sharpened | medium | Sc, CS, A, B, C, D, E, F, J, K, M, O | Owner ruling, then research or prototype |
| [H5](#h5-many-proofs-and-explanations-within-reach) | Many proofs and explanations, within reach | sharpened | low | Sc, CS, A, B, C, D, E, F, K, M, O, P, EX, R | Owner ruling, then prototype |
| [H6](#h6-proof-idea-against-logical-packaging) | Proof idea against logical packaging | sharpened | medium | Sc, CS, A, B, C, D, E, F, H, K, M | Research, owner ruling, prototype |
| [H7](#h7-making-definitions-and-conjectures-practised) | Making definitions and conjectures, practised | sharpened | low | Sc, CS, B, C, D, E, F, H, N, O, EX | Research, then prototype |
| [H8](#h8-new-and-simpler-proofs-provenance-irrelevant) | New and simpler proofs; provenance irrelevant | against in part | medium | Sc, CS, C, D, E, F, H, J, K, M, EX | Owner ruling, research, prototype |
| [H9](#h9-unity-shown-none-invented) | Unity shown, none invented | sharpened | low | CS, C, D, H | Owner ruling, then prototype |
| [H10](#h10-git-validation-lean-review) | Git, validation, Lean, review | against in part | medium | Sc, CS, B, D, E, H, J, K, M, JP | Owner ruling, prototype, research |
| [H11](#h11-no-drafted-canon-computed-importance) | No drafted canon; computed importance | sharpened | medium | Sc, CS, B, D, E, F, K, M | Owner ruling, research, prototype |
| [H12](#h12-starting-where-proofs-begin) | Starting where proofs begin | sharpened | low | CS, B, F, K, P, EX | Research, then prototype |
| [H13](#h13-no-courses-nothing-completed) | No courses; nothing completed | unsettled | low | Sc, CS, B, C, F, G, I, N, P | Owner ruling, then prototype |
| [H14](#h14-any-unit-at-any-time) | Any unit at any time | sharpened | low | Sc, CS, A, C, F, I, J, O, P, R | Owner ruling, then prototype |
| [H15](#h15-unlock-rule-trust-as-a-debt) | Unlock rule; trust as a debt | sharpened | low | Sc, CS, A, B, C, D, E, F, G, M, O | Owner ruling, research, prototype |
| [H16](#h16-computed-curricula-math-academys-principles) | Computed curricula; Math Academy's principles | sharpened | low | Sc, CS, A, B, E, F, G, I, P, EX, R | Research, prototype, owner ruling |
| [H17](#h17-progress-on-connections-thicken-first) | Progress on connections; thicken first | sharpened | low | Sc, CS, A, E, G, I, K, O, P | Research, then prototype |
| [H18](#h18-finding-theorems-for-oneself) | Finding theorems for oneself | sharpened | low | Sc, CS, A, B, C, E, F, G, H, I, J, N, JP, EX, R | Research, then prototype |
| [H19](#h19-hours-in-archē-learner-always-chooses) | Hours in Archē; learner always chooses | against in part | low | Sc, CS, A, B, C, F, H, I, J, K, M, N, O, P, JP, EX, R | Owner ruling, prototype, research |
| [H20](#h20-system-checks-proofs-and-recognises-techniques) | System checks proofs and recognises techniques | against in part | medium | all 20 | Prototype, owner ruling, research |
| [H21](#h21-uploads-as-evidence-or-target) | Uploads as evidence or target | sharpened | low | Sc, CS, F, G, H, I | Owner ruling, prototype, research |
| [H22](#h22-faithful-knowledge-profile-with-confidence) | Faithful knowledge profile with confidence | against in part | medium | all 20 | Research, then prototype |
| [H23](#h23-one-engine-keep-deepen-expand) | One engine: keep, deepen, expand | sharpened | low | Sc, CS, A, B, C, F, G, I, J, O, P, EX, R | Research, then prototype |
| [H24](#h24-public-profiles-to-find-partners) | Public profiles to find partners | unsettled | low | Sc, CS, C, I, J, N, R | Owner ruling, then prototype |
| [H25](#h25-free-ai-at-cost-donations) | Free; AI at cost; donations | sharpened | low | CS, H, K, JP, R | Research; owner ruling |
| [H26](#h26-nextjs-vercel-and-neon) | Next.js, Vercel and Neon | not examined | high | none | Owner ruling (out of scope) |
| [H27](#h27-mathematics-first-siblings-later) | Mathematics first; siblings later | not examined | high | none | Owner ruling (out of scope) |
| [P1](#p1-no-points-streaks-or-comparison) | No points, streaks or comparison | unsettled | low | Sc, CS, A, C, F, G, H, I, J, P, EX, R | Owner ruling, then prototype |
| [P2](#p2-profile-only-from-ordinary-work) | Profile only from ordinary work | against in part | low | Sc, CS, A, B, C, E, F, G, H, N, P, JP, EX, R | Owner ruling (Q78), then prototype |
| [P3](#p3-ai-spent-at-authoring-not-at-use) | AI spent at authoring, not at use | unsettled | low | Sc, CS, A, B, C, E, F, G, H, J, K, M, N, JP, EX, R | Owner ruling, research, prototype |
| [P4](#p4-three-visible-content-states) | Three visible content states | against in part | medium | Sc, CS, B, C, D, E, F, H, K, M, EX | Owner ruling, research, prototype |
| [P5](#p5-one-unit-one-kind-computed-lesson) | One unit, one kind; computed lesson | against in part | low | Sc, CS, A, B, C, D, E, F, G, J, K, M, N, O, P, EX | Owner ruling, then prototype |
| [P6](#p6-checkable-reasons-on-connections) | Checkable reasons on connections | sharpened | medium | CS, A, C, D, E, F, H, K, M | Owner ruling, then research |
| [P7](#p7-hours-kept-out-of-the-daily-view) | Hours kept out of the daily view | unsettled | low | CS, A, C, E, F, G, I, P | Prototype, research, owner ruling |
| [P8](#p8-alternative-proofs-in-archēs-own-lean) | Alternative proofs in Archē's own Lean | sharpened | medium | CS, D, E, F, H, K, M, EX | Prototype, research, owner ruling |
| [P9](#p9-route-gaps-set-the-build-order) | Route gaps set the build order | unsettled | low | CS, C, E, F, K | Owner ruling, then prototype |

Legend of report letters (each links to the report; ticket in brackets): [Sc](../scouting.md) scouting (#10); [CS](../case-study-finite-products-compact.md) first case study (#11); [A](../learning-and-memory.md) learning and memory (#14); [B](../proof-learning.md) proof-based mathematics at university (#15); [C](../mathematicians-accounts.md) mathematicians' accounts (#16); [D](../philosophy-of-practice.md) philosophy of practice (#17); [E](../formal-knowledge.md) formal knowledge (#18); [F](../learning-systems.md) learning systems (#19); [G](../measuring-understanding.md) measuring understanding (#20); [H](../ai-in-learning.md) AI in learning (#21); [I](../motivation.md) motivation (#22); [J](../neighbouring-crafts.md) neighbouring crafts (#23); [K](../engineering.md) engineering (#24); [M](../formal-to-informal.md) formal to informal (#25); [N](../artists-and-scholars.md) artists and scholars (#26); [O](../abstraction.md) abstraction (#27); [P](../individual-differences.md) individual differences (#28); [JP](../judging-proofs.md) judging proofs (#12); [EX](../exercises.md) exercises (#13); [R](../teacher-and-peers.md) teacher and peers (#33). Field L, the owner's interview (#29), has not run and is in no basis.

## Verdicts in full

Each subsection gives the hypothesis in the vision statement's words, the verdict and its statement, the sharpened wording where there is one, the basis, the strongest evidence, the conflicts between reports, the confidence, how to settle it, and the skeptic's objections. Every verdict was drafted, attacked by a skeptic agent and revised; the full objections and the answers to them are in the `objections_answered` field of [`round-1-data/verdicts.json`](round-1-data/verdicts.json), which also holds every source key of each basis. Read status (in full, in part, abstract only, second-hand) is in the `strongest_evidence` field of the same file where the reviser gave it, and otherwise in each report's source table. For the nine 'against in part' verdicts, the subsections below give it for the sources the verdict turns on, taken from those two places.

**How findings are cited.** A finding is cited by the report letter and the report's own id: A12 is finding A12 of field A, and P2 under 'P' is finding P2 of field P. Several reports number findings F1, F2 and so on, so those carry their report's letter: CS F6 (case study), EX F5 (exercises), JP F1 (judging proofs), R F10 (teacher and peers). The nine proposals are written 'proposal P1' and so on in this synthesis's own text; quoted text (statements, wordings, follow-up questions, critic items) keeps its own usage, where a bare P-number beside H-numbers or Q-numbers means a proposal. Scouting cites its numbered paragraphs (3.1.6) and question rows (Q/...). 'Q' followed by a number is one of the case study's 165 questions.

**How sources are counted.** The counts are those each reviser gave; they were not redone here. They follow two conventions: some count every source cited after merging duplicates by author and year, others only the sources that carry the verdict. Each subsection says which ('all cited' or 'that carry the verdict'). The critic asks that the next round recount every item on one convention ([What the critic found missing](#what-the-critic-found-missing)).

**Additions after the critic.** Where the separate completeness critic asked for evidence to be added to a verdict, it is given in a line marked 'Added after the critic'. These lines change no verdict word, statement, wording or confidence.

**Terms used below.** *d* and *g* are standardised effect sizes: the difference between two groups in standard deviations (by convention about 0.2 is small, 0.5 medium, 0.8 large; a negative value favours the comparison). *r* is a correlation, from -1 to 1. *Kappa* measures agreement between raters beyond chance (0 is chance, 1 perfect). *I²* is the share of the spread between studies that reflects real differences rather than chance. *AUROC* is the chance that a measure ranks a listed item above an unlisted one (0.5 is chance, 1 perfect). *NMI* and *F1* score how well two groupings or labellings agree (0 to 1). A *meta-analysis* pools many studies; a *controlled* or *randomised* study assigns conditions; *observation* watches without assigning; *testimony* is what practitioners report; *inference* is a report's own reasoning. A *false pass* is a flawed proof a judge accepts; a *false fail* a correct one it rejects; the *base rate* is the share of submissions that are flawed. *Spacing* spreads practice over time; *interleaving* mixes problem types; *retrieval practice* is recalling rather than rereading; *expertise reversal* is help that aids newcomers and hinders experts; a *concept image* is the picture a learner holds of a concept, as against its definition. *Lean* is a proof assistant and *Mathlib* its main library. In the workflow, a *digest* is one agent's structured summary of one report, a *slice* gathers every digest row bearing on one item, `settle_by` says how a verdict could be settled, a *rider* is a second question attached to a follow-up, and the *resolver* is the agent that settled the follow-ups and objections.

**Length.** Each subsection quotes the verdict's statement and sharpened wording verbatim, so that the next synthesis can compare them mechanically; with those, subsections run to about 450 words on average rather than the 150 to 300 first planned.

**The fixed audience.** Every verdict below rests on evidence from other populations. No source in any report studied adults who study proof-based mathematics for years for its own sake.

### H1. What understanding is

*Hypothesis:* To understand a piece of mathematics is to be fluent in its language and concepts, to see what it uses and illuminates and what uses and illuminates it, and to know it apart from its near neighbours.

**Verdict:** sharpened. **Confidence:** medium.

**Statement.** No report goes against any clause of H1 as a definition: ten narrow it, one supports it, and measuring-understanding goes against a reading about measurement only. Fluency includes using definitions as the authority and the written register of proof (observation of undergraduates). Understanding a proof has named facets (Mejía-Ramos et al. 2012). Telling a result from its neighbours has one tested form, matched non-examples, with fourth-graders on one concept; true and false neighbours with separating witnesses are the case study's own inference on one theorem. No item of any kind was found for 'illuminates'. Whether intuition or named abilities are missing legs is for the owner. Nothing studied adults who study proof-based mathematics for years for its own sake.

**Sharpened wording:**

> To understand a piece of mathematics is to be fluent in its language and concepts (using definitions as the authority and writing in the register of proof), to see what it uses and illuminates and what uses and illuminates it, and to know it apart from its near neighbours, true and false, with the objects that separate them. Evidence of understanding records its form (recognising, following or producing); a success at recognising or following does not by itself show producing. What a learner sees a piece illuminate has no tested measure of any kind. Seeing a connection unprompted can be probed by an item that does not name it, scored before and after a hint; this is tested outside proofs only.

**Basis.** Reports and findings: Sc (3.1.6, 3.1.11, 3.1.15, 3.1.18, 3.1.19, 3.1.21, 3.2.13 (provisional note, not given a deep read)); CS (F3, F5, F6, F10); A (A12, A16, A17); B (B6, B7, B8, B9); C (C1, C2); D (D3, D7, D11, D12, D13, D18); G (G1, G3, G4, G5, G12, G15, G17, G18); H (AI22); J (J6); M (M4); O (O3, O5, O7, O8, O10); EX (F1, F5, F7, F10, F16, F17). Key sources: Tall and Vinner 1981; Edwards and Ward 2004; Mejía-Ramos et al. 2012; Davies 2020; Klausmeier and Feldman 1973; Thurston 1994; Inglis 2013. Distinct sources: 77 distinct writings, all cited (about 74 independent witnesses); fewer than twenty bear directly on a clause.

**Strongest evidence.** Observation of undergraduates (concept image; the proof-comprehension model; a judged summary correlating .28 with a comprehension test) and mathematicians' testimony. Controlled support is narrow: matched non-examples with fourth-graders on one concept.

**Conflicts.** Field G's 'against in part' targets a reading about measurement; its .28 finding is why the wording no longer ranks producing above following. Possible further legs (intuition; a 'can do' leg) are filed as sharpening by their own reports; completeness is left to the owner. Conversion between forms stays an untested axis.

**Settle by.** Owner ruling on an intuition leg, a 'can do' leg and conversion between forms; research on an operational meaning of 'illuminates'; then a prototype testing whether rule-checked items reach the three legs, and the unhinted-then-hinted connection item on proofs.

**Skeptic's objections.** 6 raised (3 major), all accepted, one in part. Accepted: the forms clause dropped; producing no longer ranked above following; 'illuminates' said to have no tested measure; the count redone. Rejected: that the possibly missing legs make the verdict 'against in part'.

### H2. Depth as concentrated breadth

*Hypothesis:* Depth is breadth concentrated around a point. The ideal is that the mind dwells in the mathematics and the mathematics in the mind.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** Nothing was found on 'concentrated around a point': no study tests it, and the case study could not say what the point is. Only a looser reading, depth as breadth of connected grasp, has anything, and it is weak: Thurston's many ways of thinking about one idea, which its report reads as matching H2; an anonymous answer describing a 'catalogue of connections'; philosophical argument (Avigad, Ylikoski); one controlled study with adult crowd workers, only consistent (Lampinen–McClelland 2018). Daf Yomi testimony on pace cuts both ways. The second sentence, the mind dwelling in the mathematics, has only Littlewood's testimony. Nothing studied the fixed audience.

**Basis.** Reports and findings: CS (F8); A (section 6); C (C1, C7); D (D7); E (E17); I (I13); O (O1, O8). Key sources: Thurston 1994; Avigad 2008; Ylikoski 2009; Lampinen and McClelland 2018; Littlewood 1967. Distinct sources: 17 in the basis, all cited; 8 bear on the looser reading and none on 'concentrated around a point'.

**Strongest evidence.** One controlled study, only consistent with the looser reading (adult crowd workers, read in part); otherwise testimony and argument.

**Conflicts.** Field I's testimony on the pace of Daf Yomi points both ways. Field D notes that 'depth' has at least three senses in its sources. Field C's 'medium' is confidence in what the testimony says, not in H2. The verdict word applies to the looser reading (depth as breadth of connected grasp); on H2 as worded nothing was found.

**Settle by.** Owner ruling on what 'depth' and 'the point' mean (the case study could not say); then a prototype of a route measure that values what a route leaves behind. The second sentence is an ideal that may need no test.

**Skeptic's objections.** 3 raised (1 major), all accepted, one in part. Thurston and an anonymous answer are now kept apart; Littlewood bears only on the second sentence; 'unsettled' is kept rather than 'no evidence found', because three reports give a bearing on the looser reading.

*Note from the critic.* The critic's caveat on testimony applies (field C's C5: mathematicians' accounts leave out failures and false steps). H2 rests largely on testimony; no confidence is raised.

### H3. Techniques understood like theorems

*Hypothesis:* A technique is understood in the same three ways as a theorem, and understanding techniques ranks just below understanding theorems. Every proof and exercise shows where else its techniques appear, so no learner has to think of asking.

**Verdict:** against in part. **Confidence:** low.

**Statement.** Two readings of H3's last sentence meet evidence against them, all weak. (a) An exercise that names its technique, or where else it appears, before the attempt gives away the choice that mixed practice trains, and leaves choosing unmeasured: craft testimony (chess, Go, Moscow circles) and inference from interleaving trials, which are mixed. (b) 'So no learner has to think of asking': for Pólya the asking is the practice, and knowing a technique is not choosing it (Schoenfeld 1979, seven students, problems). Showing 'where else' after the attempt is itself untested, as are 'same three ways' and 'ranks just below'. Three reports' critics downgraded their own 'against'. Nothing at proof level or with the fixed audience.

**Sharpened wording:**

> Against in part: the clause 'every proof and exercise shows where else its techniques appear, so no learner has to think of asking', read as (a) an exercise naming its technique, or where else it appears, before the learner's attempt, or (b) the learner never being asked where else a technique applies. What the evidence supports: a technique is held as a unit with its cue, set-up and conditions of use, and is practised by using it, not only by naming it. Worked proofs name their techniques and may show where else they appear, with two cases and a prompt to compare. An exercise does not name its technique, or where else it appears, before the learner's attempt, so that choosing is practised and can be measured; the learner may be asked where else it applies before any list is shown. Design bets, untested: that a technique is understood in the ways a theorem is, perhaps with a fourth way (calling it up unprompted); that understanding techniques ranks just below understanding theorems; that naming after the attempt trains choosing; and that pointers should be offered rather than pushed once the profile shows the learner knows the material.

**Basis.** Reports and findings: Sc (Q/Part-task, Q/Whole-task, Q/Comparison, 3.1.9, 3.1.19); CS (F5, F6, F9); A (A12, A13, A14, A16); B (B1, B9, B10, B11, B14, B15); C (C2, C9, C10, C11, C19); D (D1, D2, D4, D7, D11); E (E6, E21); F (LS1, LS7, LS9, LS12); H (AI16); J (J1, J2, J4, J5, J6); M (M4, M8); N (N5, N6); O (O2, O4, O7); EX (F1, F5, F14, F16, F17); R (F10). Key sources: Rohrer et al. 2020; Rohrer and Taylor 2007; Brunmair and Richter 2019; KGLH 2023; Schoenfeld 1979; Pólya 1945; Catrambone 1998 (counter-evidence). Distinct sources: 82 after merging, all cited; about 11 bear on the two named readings, 4 of them craft testimony.

**Strongest evidence.** Controlled interleaving trials with pupils and mostly undergraduates on non-proof material (mixed; I² = 77%): Rohrer et al. 2020 (read in part by field A), Rohrer and Taylor 2007 (read in full by the case study), Brunmair and Richter 2019 (read in part) and KGLH 2023 (read in part by exercises). Craft testimony, and think-aloud protocols with seven undergraduates (Schoenfeld 1979, read in full by fields C and J). Nothing at proof level.

**Conflicts.** Three reports' critics downgraded their own 'against'; the labels kept by J, EX and C were narrowed but stood. Labels in worked examples helped transfer, which supports naming in worked proofs, not on exercises. Interleaving harmed higher achievers in the year-long trial, the population nearest the audience.

**Settle by.** Prototype comparing technique and 'where else' shown before the attempt, after it, or after asking the learner first; research on agreement on a technique vocabulary (0.24 to 0.52 so far, none on proof techniques); owner ruling on which moves earn technique units (rules tried kept 3 or 16 of 33) and on whether 'ranks just below' is a value judgement.

**Skeptic's objections.** 7 raised (5 major), all accepted, one in part. Counter-evidence moved out of the case for 'against'; the year-long null and the spacing confound added; 'same three ways' and 'ranks just below' marked as untested design bets. 'Against in part' kept because two readings are named, at low confidence.

### H4. Small units of four kinds, in clusters

*Hypothesis:* The library is an ever-growing collection of small units in organic clusters. Its kinds are statements (definitions and theorems), proofs, techniques, and examples (including counterexamples).

**Verdict:** sharpened. **Confidence:** medium.

**Statement.** Twelve reports bear on H4; none goes against storing small units, and none studied the fixed audience. "Small" has no rule: four design cuts of one theorem gave 83, 40, 38 and 40 units, and working systems set grain by convenience, load or pass rates, untested. The four kinds hold hard cases only by rulings H4 does not make (refutations, logical principles, a dropped hypothesis, characterisations and bridges, typed facts about examples, technique families). Clusters were examined in part: the subject classification is too coarse to define them, computed communities match a library's folders only moderately, working systems keep them as editorial courses; hand-drawn clusters were untested. How units are shown to a learner is outside H4 and open.

**Sharpened wording:**

> The library stores small units, with grain set by a stated rule that is itself to be tested, of four kinds (statements, proofs, techniques, examples), plus explicit rulings on where these belong: refutations and tempting false statements; a theorem with one hypothesis dropped; logical principles and any background or proof-writing layer; a concept's several characterisations and the typed bridges between them; typed facts about examples (a property's value, implications, closure under constructions); families of techniques and the cues above them; and, as candidates, a type of task and a technique's scope. Whether every kind takes a two-level shape (one thing above, several variants below) is open. Examples should include untypical and degenerate cases (our inference from observed concept images); whether they must be discussed is untested. Clusters are not defined by the subject classification; how they are drawn, and whether what hangs on a boundary is frozen or recomputed when it moves, is open. How stored units are shown to a learner is a separate, open question.

**Basis.** Reports and findings: Sc (Q/Connecting text, Q/Reading order, Q/Separate elements first, Q/Part-task, Q/Whole-task, Q/Proof study, Q/Studies missed, 3.1.8 b1); CS (F3, F5, F10, Q05); A (A7, A13, A15); B (B1, B7, B9, B10, B12, B15); C (C4, C9, C19); D (D2, D3, D13, D14); E (E5, E6, E7, E16, E17, Q110 row); F (LS9, Q110 row); J (J2, J6, Q22); K (K13, K14); M (section 4 table, section 3 Q62 row); O (O1, O2, O3, O4, O9, O10). Key sources: Li 2026; Bannister 2018; Tall and Vinner 1981; Edwards and Ward 2004; Fuller 2011; Mathlib, Stacks and pi-Base observed. Distinct sources: 68, all cited.

**Strongest evidence.** Observation of libraries and databases, and the agent-run case study; no people. Undergraduates' concept images lie behind the examples clause. Display evidence (Fuller 2011) is recorded but does not carry the verdict.

**Conflicts.** Scouting codes H4 'mixed' because connecting text helps low-knowledge readers; this is resolved by putting how units are shown to a learner outside H4. Field B's B1 (plain linear text has no tested rival) stands as the only proof-level display evidence. The case study withdrew its claim that H4 lacks kinds.

**Settle by.** Owner ruling on the kinds and on a grain rule; research or a prototype on how clusters are drawn and whether they are frozen or recomputed; a separate display prototype comparing linear proof text with small units shown in a computed sequence, by prior knowledge.

**Skeptic's objections.** 6 raised (3 major), all accepted. 'No report examined clusters' was wrong (E17 and field F did) and is removed; the display clause is dropped from the wording; the list of kinds needing a ruling is extended.

### H5. Many proofs and explanations, within reach

*Hypothesis:* Each theorem has many proofs and each idea many explanations. Each has its own prerequisites, and a learner sees those within reach.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** Nothing studied the fixed audience. "Many proofs, each with its own prerequisites" holds as structure: three proofs of one result need different things (case study), 43.9% of Mathlib's edges are proof-only (Li 2026), and upstream libraries keep one proof per result, so Archē must hold the alternatives. Mathematicians value several proofs for named gains (testimony). "Each idea many explanations" is untested: no study varies the number; undergraduate proof-presentation trials gave no reliable gain. Generic self-explanation training helped proof comprehension (Hodds 2014; one group, unrepeated). Prompted comparison helps (mostly school pupils, largely one group's algebra programme); when to compare, and the order of original and modern proofs, are unsettled. "Within reach" has no rule.

**Sharpened wording:**

> Each theorem may have many proofs, held in Archē itself, each with its own prerequisite list (proof-level, not theorem-level). A learner is shown the proofs whose prerequisites are within reach under a stated rule for reach, each proof naming its gain (for instance a motivated proof kept beside the shortest). Where two proofs are shown together, the learner is prompted to align them; whether comparison comes at first meeting or after one proof is known, and whether an original proof comes before or after a modern one, are open and may depend on the learner. Whether many explanations of one idea help is untested; the better-supported default for reading a proof is generic self-explanation training, and an explanation states where it breaks down.

**Basis.** Reports and findings: Sc (Q/Connecting text, Q/Comparison, 3.1.10 b1-b3, 3.1.11 b2, 3.1.13 b2, 3.1.21 b1); CS (F1, F2, F4, F9, F10, F11); A (A8, A12, A15); B (B1, B12); C (C1, C2, C15, C16, C19, C22, Q59 row); D (D6, D10, D11, D15); E (E1, E4, E7, E22); F (LS7, LS8, LS10, LS14); K (K3, K14); M (M4, M5); O (O1, O2, O10); P (P6); EX (F16); R (F10, F11). Key sources: Li 2026; Hodds et al. 2014; Alfieri et al. 2011; Fuller 2011; Roy, Inglis and Alcock 2017; Glaubitz 2011. Distinct sources: 65, all cited.

**Strongest evidence.** For structure, observation of Mathlib and the case study's re-derived proofs. For teaching, randomised trials with mathematics undergraduates of self-explanation training (one group, not repeated), null presentation trials, and a comparison meta-analysis of mostly school pupils.

**Conflicts.** When to compare (at first meeting or after one proof is known) and the order of original and modern proofs are left open: the evidence points both ways and is mostly from school algebra.

**Settle by.** Owner ruling on the rule for 'within reach' and on what an explanation is, as distinct from a proof's idea; then a prototype with proof-based learners comparing one proof read after self-explanation training with two proofs and a prompt to align them, varying timing and order.

**Skeptic's objections.** 5 raised (3 major), all accepted. Timing and order left open; the comparison base presented as one group's programme; confidence lowered to low (medium holds only for the structure clause).

*Note from the critic.* The critic adds an accessibility conflict: explanations given only as pictures would put units out of reach for blind readers, which changes the computed paths (H5, H15). Whether accessibility belongs to wave 1 is an owner question.

### H6. Proof idea against logical packaging

*Hypothesis:* A proof has an idea and a logical packaging (direct, contrapositive, contradiction). Variants are grouped under one idea.

**Verdict:** sharpened. **Confidence:** medium.

**Statement.** The split of idea from packaging is not contradicted: experts make it, and formal proofs state packaging but rarely an idea. Two readings lack support, without being refuted. Packaging as only three logical forms: the case study found tellings beyond them, and citing a lemma against inlining it splits the criteria. Grouping as an applicable partition: no sameness test is agreed or measured; formal criteria collapse in classical logic or are too fine (Došen 2003; Straßburger 2006; Nikolaou 2026; carried to informal proofs by inference), a kernel cannot tell proofs apart, and mathematicians' tests rival (Gowers 2007). A proof can be correct while its stated idea is false, so the idea needs its own check. Nothing studied learners.

**Sharpened wording:**

> A proof has a stated idea, written by people (formal proofs rarely state one) and checked apart from the proof's correctness, and a packaging recorded on several axes: logical form (direct, contrapositive, contradiction and others), which lemmas are cited or inlined, and others. Sameness of idea between two proofs is recorded pair by pair under a stated test, with its evidence; 'one idea' groupings are a derived view that may differ by test and by the definitions in force.

**Basis.** Reports and findings: Sc (Q/Studies missed); CS (F2, F11); A (A17); B (B1, B9); C (C12); D (D1, D2, D4, D5); E (E21); F (LS8, LS9); H (AI13, AI22); K (K3, K14); M (M4). Key sources: Došen 2003; Straßburger 2006; Nikolaou 2026; Gowers 2007; Dawson 2015; Fuller 2011. Distinct sources: 32, all cited, on a recount (separate Mathlib and ProofWiki documents counted once each).

**Strongest evidence.** Mathematical results on proof identity carried to informal proofs by inference; observation of Mathlib; mathematicians' testimony. No agreement study of mathematicians judging sameness; no learners.

**Conflicts.** The bearing matrix codes fields D and K 'against in part', but D's own table says 'not operational as written, and sharpened', and K's 'against' targets machine checking of grouping, which H6 does not claim. Resolved as sharpened: no report reads the parenthesis as a complete list, and the grouping leg lacks support rather than being refuted.

**Settle by.** Research first: an agreement study of mathematicians judging pairs of proofs under stated tests; then an owner ruling on the record format (pair records with a derived grouping) and the packaging axes; a prototype only after that.

**Skeptic's objections.** 3 raised (1 major), all accepted. The draft's 'against in part' became 'sharpened'; Hamami and Morris moved out of the case against grouping; sources that do not bear were removed.

### H7. Making definitions and conjectures, practised

*Hypothesis:* Ways of making definitions and conjectures are seen and practised, as proving techniques are.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** For "practised", no evidence was found: no report found outcome evidence for practising the making of definitions or conjectures at university level, and nothing points against H7. Nothing studied the fixed audience. The evidence specifies what can be shown: mathematicians name the moves (drop a hypothesis, specialise, generalise, define so a proof goes through, Lakatosian repair), definitions have typed justifications (one subfield), and discovery programs list moves never checked against practice. Practice formats exist without outcome data: prove-or-disprove-and-salvage, Moore open questions, guided reinvention with a live guide. Example-generation trials (Iannone 2011; Kinnear 2022) found no gain but test examples, not H7. Recognition-only marking and a neutral check on AI conjectures are report inferences.

**Sharpened wording:**

> The named moves of making definitions and conjectures (dropping or weakening a hypothesis, specialising and generalising, defining so that an existing proof goes through, repairing a refuted claim) can be shown as units or prompts. Whether practising them deepens understanding is untested, and no practice format has outcome data; candidate formats to prototype are prove-or-disprove-and-salvage items, all-but-one-clause constructions and guided reinvention, each needing a judge wherever a learner's own definition or conjecture is assessed and a neutral check on any AI-proposed one. Whether machine-markable versions capture the activity is itself to be tested.

**Basis.** Reports and findings: Sc (3.1.9 b1, 3.1.9 b3, 3.1.10 b2-b3, 3.1.14 b1-b2); CS (F5, F10); B (B11, B12); C (C14, C15, C18, C22); D (D11, D13, D14); E (E11, E12, E13); F (LS12); H (AI14); N (N5, N7); O (O4); EX (F7, F17). Key sources: Lakatos 1976; Gowers 2025; Werndl 2009; Colton 1999; Iannone 2011; Kinnear 2022; Reinholz 2022. Distinct sources: 64, all cited.

**Strongest evidence.** Testimony that the moves exist and can be named; observation of discovery programs. The nearest controlled studies test example generation, not H7. No practice format has outcome data.

**Conflicts.** Field C's 'supported' covers only the naming of moves. Fields EX, B and F say practice is untested, not refuted. Field O withdrew its 'partly supported'. That machine-markable versions capture only recognition is EX's own inference. So 'practised' has no evidence found; the verdict word records that the 'seen' clause is specified.

**Settle by.** Research first: read Zandieh and Rasmussen 2010 and Alcock and Simpson 2017 (both on the owner's fetch list); then a prototype of candidate practice formats, with a human or tested judge for learners' own definitions and conjectures.

**Skeptic's objections.** 2 raised (1 major), accepted, one in part. Kinnear 2024 removed as not bearing; the statement now opens by saying no evidence was found for 'practised'. 'Sharpened' kept because the 'seen' clause is specified.

### H8. New and simpler proofs; provenance irrelevant

*Hypothesis:* The library keeps finding new proofs and simplifying old ones, so the route from any learner to any theorem gets shorter. Who or what produced a proof does not matter. New results may be contributed to research where that is welcome.

**Verdict:** against in part. **Confidence:** medium.

**Statement.** Against in part, on 'who or what produced a proof does not matter' read as how proofs are checked and believed. Mathematicians let authorship shape checking (Weber2008, n = 8; editors in Greiffenhagen2024 and Geist2010), and an eminent author raised persuasion for heuristic and visual arguments but not formal proofs (Inglis2009). No study of mathematicians varied machine against human authorship; experts dispute it in one thread. As library policy the clause can stand, with provenance recorded. 'Simpler' and 'shorter' have no single order (Dawson2015; six measures gave four orders), so each needs a named measure and start. Route shortening and research contribution were not examined. Nothing studied the fixed audience.

**Sharpened wording:**

> The library keeps finding new proofs and simplifying old ones. A further proof is admitted by a stated rule and names its gain over the stored proofs: a shorter route from a named start under a named measure, fewer prerequisites, less computation, weaker premises, wider validity, more information, or independence from the stored proofs' key lemma. Whether routes from learners to theorems actually get shorter is untested and is to be measured. Who or what produced a proof does not by itself decide whether it is admitted or shown, but its provenance is recorded and shown. Every proof passes an independent check before it counts as correct; whether that check's standard depends on recorded provenance (for example a higher standard for machine-written proofs) is open. Review guards against deferring to machine verdicts. New results may be contributed to research where that is welcome (not examined).

**Basis.** Reports and findings: Sc (3.1.9 b2, 3.1.22 b1); CS (F8, F12); C (C15); D (D6, D10, D16, D17); E (E1, E13, E12 (by extension only)); F (LS7); H (AI12, AI15, AI17, AI25, AI26, AI27); J (J10, J9); K (K5, K6, K7, K8, K14); M (M9); EX (F13). Key sources: Weber 2008; Inglis 2009; Greiffenhagen 2024; Geist 2010; Dawson 2015; Altay 2024. Distinct sources: 19 that carry the verdict.

**Strongest evidence.** Small studies of mathematicians: a think-aloud with 8 (Weber 2008, read in part), editor interviews (Greiffenhagen 2024 and Geist 2010, each read in full by field D), a survey of 118 (Mejía-Ramos and Weber 2014, read in full by fields B and D) and interviews read as an abstract only (Davies 2021). Experiments on about 384 researchers and undergraduates measuring persuasion (Inglis 2009, read in part by field H). Machine against human authorship was varied only with other populations (Altay 2024, news headlines, read in part) or in studies read as abstracts only (Gallegos 2026, Flores-Cruz 2026). For 'simpler', testimony and our own computation. Nothing measured route length.

**Conflicts.** Fields H and J go against the provenance clause; K and D say provenance helps reviewers. Resolved for the descriptive reading; as library policy the clause stands, with provenance recorded and the check standard open.

**Settle by.** Owner ruling on the rule for admitting further proofs, the measure of 'simpler', and whether provenance sets the check standard; research planting known errors and measuring detection by provenance; then a prototype measuring route lengths as the library grows.

**Skeptic's objections.** 4 raised (2 major), all accepted, one in part. The reason for the verdict was corrected (Tao's remark concerns checked proofs) and the verdict now names the descriptive reading; 'the same independent check' dropped; the count cut to 19 carrying sources.

### H9. Unity shown, none invented

*Hypothesis:* The library shows unity where mathematics is unified and invents none where it is not.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** No report tested H9 with learners, and nothing studied the fixed audience. Philosophical argument (Lange2009, Lange2026; contested) says cases hold 'for one reason' when one uniform proof treats them all from a shared form; whether a proof is uniform is a reviewed judgement, not a mechanical check. In one second-hand case a unification measure disagreed with a mathematician. Mathematicians' sameness verdicts depend on range and level (Gowers2007). That an AI-proposed unity needs a neutral check is one report's inference from model benchmarks. Whether formal views between theories can warrant unity, and whether a unity is one unit or a bridge, are untested or open.

**Sharpened wording:**

> The library asserts unity only with a stated warrant: a stored uniform proof together with a reviewed judgement that it treats all cases from a shared form. Without a warrant the library says 'no common reason is known'. A proposed unity, including one an AI proposes, is marked as conjecture until it is reviewed. Whether a checked map or view between theories can also serve as a warrant is untested and open. Whether a unity is shown as one unit or as a bridge between units is an owner ruling.

**Basis.** Reports and findings: CS (F2, F3, F9); C (C12); D (D1, D2, D3, D11, D12, D13); H (AI14). Key sources: Lange 2009 and 2026; Hafner and Mancosu 2005 (second-hand); Gowers 2007. Distinct sources: 6 that carry the verdict.

**Strongest evidence.** Philosophical argument (contested), one second-hand case, one mathematician's testimony, and model benchmarks used by inference. No learners, no controlled study.

**Conflicts.** Fields O and E have H9 rows (not tested; formal views between theories could make unity computable) but carry no sharpening, so their sources are left out. The case study's split of one fact into two units and a bridge follows from its own assumed rule, so it is not evidence for bridges.

**Settle by.** Owner ruling on what warrant a unity needs, on adopting 'no common reason is known', and on one unit or a bridge; then a prototype with learners.

**Skeptic's objections.** 2 raised (1 major), all accepted. A checked view between theories is no longer a sufficient warrant; 'checkable' replaced by 'reviewed'; the count cut to 6.

*Note from the critic.* The critic's caveat on testimony applies; H9 rests largely on testimony and argument. No confidence is raised.

### H10. Git, validation, Lean, review

*Hypothesis:* Content lives in git, is validated, is checked against Lean where possible, and is reviewed. Only learner data lives natively in the database. Archē may use external formal libraries and contribute to them.

**Verdict:** against in part. **Confidence:** medium.

**Statement.** Against in part, on 'checked against Lean' read as certifying the content a learner reads. Lean certifies that a formal statement is proved, not that it says what the prose says. Formal statements were often unfaithful: 118 of 371 ProofNet Lean 4 entries (Poiroux2025), about 40% in another audit counting simplifications (Ospanov2025). Every measured fidelity check errs: of outputs passing back-translation, experts found a third flawed (Herald). Referees rarely read line by line (Greiffenhagen2024); mathematicians split on validity (Weber2008, Inglis2013). Mathlib renames hundreds of declarations a month. Read narrowly, the clause stands, sharpened. Accessibility asks that formulas be stored as structure (thin search). Nothing studied the fixed audience.

**Sharpened wording:**

> Content lives in git and is validated. Where a Lean check exists, the library states separately that the formal statement is proved, in a named environment, and that the formal statement says what the prose says. The second is a fallible claim, checked by a named method and re-checked whenever the prose or the upstream library changes. Lean alone never certifies the sentence a learner reads. Units carry Archē's own stable identifiers, not upstream names. Formulas are stored as structure that assistive tools can read. 'Reviewed' says by whom, against which written standard and how far. Only learner data lives natively in the database. Archē may use external formal libraries, and may contribute to them where an expert will defend the contribution.

**Basis.** Reports and findings: Sc (Summary 4c, 3.1.12, 3.1.13, 3.1.22); CS (F1, F9, F12); B (B8); D (D5, D13, D16, D17, D18); E (E1, E2, E3, E4, E7, E14, E16, E18, E19); H (AI12, AI13, AI15, AI23, AI24, AI25, AI26); J (J10); K (K1, K2, K3, K4, K5, K6, K8, K9, K12, K13); M (M1, M2, M3, M4, M5, M9); JP (F6, F10, F11). Key sources: Poiroux 2025; Ospanov 2025; Herald (Gao et al. 2025); Greiffenhagen 2024; Inglis 2013; Weber 2008. Distinct sources: 28 that carry the verdict.

**Strongest evidence.** Expert audits of Lean benchmarks (Poiroux 2025 and Ospanov 2025, each read in part) and method evaluations against expert labels (Herald, Gao et al. 2025, read in part); interviews with 95 editors and publishers' staff and about 100 referee reports (Greiffenhagen 2024, read in full by field D, in part by others); judgement tasks with mathematicians (Weber 2008, read in part; Inglis 2013, read in full by judging proofs, in part by fields B and H). Populations are benchmarks, translators and research mathematicians.

**Conflicts.** Field K says 'against H10 read as a guarantee'; nine reports say sharpened; all agree a formal check is not a fidelity check. Readers do over-read verification labels, so the reading is natural and the verdict word follows it.

**Settle by.** Owner ruling on what each content state claims, Archē's own identifiers and structured formula storage; a prototype of a layered fidelity screen on one area; research on review cost and on how blind learners write proofs.

**Skeptic's objections.** 3 raised (1 major), all accepted. Verdict set to 'against in part'; the Herald and Greiffenhagen figures corrected; the accessibility clause (formulas stored as structure) added; the count cut from 60 to 28.

### H11. No drafted canon; computed importance

*Hypothesis:* There is no drafted canon. The source universe is the union of leading undergraduate and master's programmes, Mathlib, Tau Ceti, Groupprops, the Stacks project, Kerodon, open textbooks, the contents of textbooks in leading series, and the nLab. If the human material proves too messy, work starts from Mathlib, Tau Ceti and free books the owner selects. Everything is written in Archē's own words. Importance is derived from the network, relative to a learner's goals, and any canon is a computed view.

**Verdict:** sharpened. **Confidence:** medium.

**Statement.** Nothing tested 'no drafted canon' against outcomes; every taught tradition examined drafts its order, which is practice, not a test. Network importance rests on one unreviewed preprint (Gangloff2026) and our own computation, whose data were deleted: use counts rank a syllabus's definitions well (AUROC 0.86), its theorems weakly (0.65). Only the preprint found depth beneath a theorem better. Every validation uses lists people drafted, so a computed canon needs outside input. The formal fallback is not neutral: Mathlib is general, renames hundreds of declarations a month, has no teaching text and steers part of its build by a syllabus list; Tau Ceti disclaims curation. Sources are fallible and not independent. Nothing studied the fixed audience.

**Sharpened wording:**

> Archē drafts no canon of its own; whether that serves learners is untested. Importance, and any canon, are computed views relative to a learner's goal. The measures are validated against lists that people drafted (syllabi, landmark lists, a library's marked main results), so a computed canon is fitted to drafted human selections. For theorems, use counts alone are weak, and other measures are untested on any syllabus. The source universe also includes π-Base and ProofWiki. Sources are treated as fallible and not independent of each other, and each source's sense of a term and its provenance are recorded. If work starts from the fallback, Archē keeps its own layer of taught definitions and statements over Mathlib and Tau Ceti, and the owner rules which source governs where they disagree. Everything is written in Archē's own words, with a house ruling wherever sources disagree.

**Basis.** Reports and findings: Sc (Summary 4a, 3.1.8, 3.1.9, 3.1.13); CS (F1, F8, F9); B (B10, B11, B15); D (D14, D17); E (E2, E7, E8, E9, E16); F (LS6); K (K1, K4, K13); M (M4). Key sources: Gangloff 2026; Li 2026; Kaliszyk and Urban 2014; Tau Ceti 2026; Wemmenhove 2024. Distinct sources: 14 that carry the verdict.

**Strongest evidence.** One unreviewed preprint and our own unrepeatable computation against one syllabus list; observation of Mathlib and Tau Ceti. Nothing beyond practice and testimony for 'no drafted canon'.

**Conflicts.** Fields C and J call 'no drafted canon' in part against, because every tradition examined drafts its order; this is practice, not an outcome test, and is not counted against. Scouting's 'no importance measure was checked against a human list' is superseded on fact, but its caution stands. E2 adds that the fallback is not neutral.

**Settle by.** Owner ruling on which source governs under the fallback, adding pi-Base and ProofWiki, house rulings on terms, and which drafted lists importance is validated against; research rerunning importance measures against several syllabi; then a prototype.

**Skeptic's objections.** 3 raised (1 major), all accepted. The wording now says a computed canon is fitted to drafted human selections; the depth result attributed to the preprint alone; the count cut from 55 to 14.

*Note from the critic.* The critic notes that H11's trigger clause ('if the human material proves too messy') and its named sources were not evaluated.

### H12. Starting where proofs begin

*Hypothesis:* Archē starts where proofs begin: after the computational courses of the first year or two at an American university.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** Two observational findings over four studies of undergraduates (Tall–Vinner 1981, Edwards–Ward 2004, Rabin–Quarfoot 2022, Alcock 2014) show that, at and beyond the transition to proof, some learners reason from concept images rather than definitions and err with quantifiers and conditionals. No prevalence was measured. The errors persist into the final year, so they mark no starting point. Evidence on whether they resolve through proof study is mixed: one course found the common types handled by the end of term, and another study (known second hand) found no change over a year. Proof checkers and Math Academy stop at introduction to proof, which shows feasibility, not evidence. No entrance check or logic layer was tested. Nothing studied the fixed audience. 14 distinct sources; 4 carry it.

**Sharpened wording:**

> Archē starts where proofs begin, after the computational courses of the first year or two at an American university, and states what it assumes beneath that start: the logic of quantifiers, negation and conditionals, and the use of a definition as the authority for a concept. Whether that layer is taught as units, checked at entry, or left to develop through proof study is to be tested.

**Basis.** Reports and findings: CS (Section 6, H12 row); B (B7, B9); F (LS1); K (K11); P (P11); EX (F2). Key sources: Tall and Vinner 1981; Edwards and Ward 2004; Rabin and Quarfoot 2022; Alcock 2014; Attridge and Inglis 2013. Distinct sources: 14, of which 4 carry it.

**Strongest evidence.** Observation of undergraduates (interview, correlational and one-course studies); small samples; no intervention, no prevalence measure.

**Conflicts.** No report goes against H12. Whether the logic develops through proof study is mixed: one course found common errors handled by term's end; another study (second-hand) found no change over a year.

**Settle by.** Research on whether a logic layer or an entrance check helps, and whether the logic develops through proof study; then a prototype stating the assumed layer and testing an entrance check with the audience.

**Skeptic's objections.** 3 raised (2 major), all accepted. The draft's assertion that the entrance examination checks the layer removed; the prevalence claim removed; confidence lowered to low; field P's P11 added as observation.

*Added after the critic.* Without changing the verdict or wording: the critic asks that the wording also state the assumed computational layer, with whether it is checked at entry left open, and that retention after disuse (Conway 1991; Bahrick and Hall 1991, second-hand) and Fisher and Keil 2015 be weighed, since self-report about past study errs in both directions. The conflicts field of H12 in [`round-1-data/verdicts.json`](round-1-data/verdicts.json) claims a 'count convention for all six items' (H12 to H17) that the other items do not share; it is left out here, and the critic asks that it be removed (item 8 of the list in [What the critic found missing](#what-the-critic-found-missing)).

### H13. No courses; nothing completed

*Hypothesis:* There are no courses and nothing is ever completed. A subject is lived with for years.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** Mathematicians' testimony (Thurston 1994 and others) describes understanding gathered over years. Programme designers (Bosch et al. 2021) say modular courses with immediate exams breed forgetting. This is weak support for "lived with for years", not for course structure. On "nothing is ever completed", precedent splits: Daf Yomi and the Geluk examinations mark completion; havruta and lectio do not. Studies of displays bear only indirectly. A running count lowered later persistence in short leisure tasks (Etkin 2016). Goal monitoring raised attainment in health (Harkin 2016). Activity fell back after a badge was earned (Anderson 2013). A truthful progress bar did not reduce survey drop-off (Villar 2013). Nothing compares courses with none. Nothing studied the fixed audience. 38 distinct sources; about 12 bear directly.

**Basis.** Reports and findings: Sc (3.1.11 b1, 3.1.17 b3); CS (Section 6, H13 row); B (B15, B17); C (C1, C4); F (LS3, LS11); G (G8, G10); I (I1, I4, I13); N (N9); P (P3, P9). Key sources: Thurston 1994; Bosch et al. 2021; Etkin 2016; Harkin 2016; Anderson 2013. Distinct sources: 38, all cited; about 12 bear directly.

**Strongest evidence.** Testimony and precedent from study traditions; controlled and observational studies of counts, badges and progress bars in other settings, bearing only indirectly.

**Conflicts.** The 'supports' concern understanding over years, not course structure. Precedent on marked completion splits. The case study infers that hours and dated targets imply endpoints.

**Settle by.** Owner ruling on whether bounded pieces (a sheet, a cycle, a dated target) may be marked complete; then a prototype with the audience comparing marked completions with none.

**Skeptic's objections.** 2 raised (both minor), accepted. Villar 2013 now reported as indirect; Anderson 2013, Etkin 2016 and Harkin 2016 added; the count recomputed.

*Note from the critic.* The critic's caveat on testimony applies. Persistence data are sent to field I (follow-up 7).

### H14. Any unit at any time

*Hypothesis:* Any unit can be studied at any time: from the foundations up, from a target down, or mixed.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** Three meta-analyses, read as abstracts only, find learner control in general has no average effect on knowledge (Karich 2014, g = 0.05; Carolan 2014; Landers–Reddock 2017). In adult training it helped skills, and sequence control was the one kind that generally did not harm. Choice between activities raised motivation least (Patall 2008, d = 0.16, fixed effects only). Low-knowledge readers understood less in an incoherent order (Salmerón 2005, 2006). Learners left alone chose massed study (Kornell–Bjork 2007). No study tested a lock: School 57's gated sheets have no outcome data, and Daniels 2022 tested difficulty order. "From a target down" is undefined (case study). Nothing studied proofs or the fixed audience. 31 distinct sources; about 11 carry it.

**Sharpened wording:**

> Any unit can be studied at any time, from the foundations up, from a target down, or mixed, and beside that freedom the system always offers a coherent computed default route, which matters most where the learner is new to an area. Free choice is kept for the learner's autonomy and is not expected by itself to improve knowledge. What a lock does, and how a descent from a target chooses its proof, are left to be ruled.

**Basis.** Reports and findings: Sc (Q/Reading order, Q/Learner control, Q/Connecting text); CS (F4); A (A6, A15); C (C15, C21); F (LS4); I (I6, I10); J (J2, J5); O (O1, O6); P (P10); R (F1, F11). Key sources: Karich 2014; Carolan 2014; Landers and Reddock 2017; Patall 2008; Salmerón 2005 and 2006; Kornell and Bjork 2007. Distinct sources: 31, all cited; about 11 carry it.

**Strongest evidence.** Three meta-analyses of learner control, abstracts only, over pupils, adult trainees and mostly non-mathematics undergraduates; controlled text-order studies with undergraduates. No proof material.

**Conflicts.** Fields I, C and J's 'against' or 'mixed' target an expectation H14 does not make, practice without outcomes, or a test of difficulty order that tests no gate.

**Settle by.** Owner ruling on what a lock does (Q38); then a prototype comparing free order with a computed default for learners new to an area.

**Skeptic's objections.** 2 raised (1 major), accepted. The sources are now described as learner control in general, not order; the skill benefit restored; all three meta-analyses marked as abstracts.

### H15. Unlock rule; trust as a debt

*Hypothesis:* A theorem unlocks when its statement is fully intelligible and at least one proof is within reach. Using a result on trust is a rare exception, mainly for computational, notation-heavy results, and is recorded as a debt.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** "Fully intelligible" cannot rest on self-judgement or on recall of definitions. Felt understanding of texts tracks tested understanding weakly (Yang 2023 meta-analysis, r ≈ 0.18; Rozenblit–Keil 2002), and undergraduates reason from concept images despite correct recall (Tall–Vinner 1981, Edwards–Ward 2004). Production after a delay helps for texts; the step to theorems is inference. "Within reach" needs a stated rule: on one theorem the agents' rule decided nothing, and Lean dependencies are not prerequisites (Li 2026). What the rule should count is untested. Mastery locks help (Kulik 1990) but are confounded with checked practice. How rare trust should be, and which results it covers, is untested. Nothing studied the fixed audience. 66 distinct sources; about 15 carry it.

**Sharpened wording:**

> A theorem unlocks when the learner has shown, by their own work and not by self-rating or recall of definitions, that they can use each definition in the forms the statement uses, and when at least one proof is within reach under a stated rule; what that rule counts beyond what is needed to state the theorem is to be tested. Using a result on trust is recorded as a debt; how rare it should be and which kinds of result it covers are untested. What an unlock permits is left to be ruled.

**Basis.** Reports and findings: Sc (3.1.15 b1-b3, 3.1.6 b2); CS (F4, F8); A (A5, A7); B (B4, B5, B7); C (C6, C21); D (D17, D4); E (E2, E4, E7, E10); F (LS3, LS4, LS8); G (G2, G9, G12); M (M6, M7); O (O3, O9, O10). Key sources: Yang et al. 2023; Rozenblit and Keil 2002; Tall and Vinner 1981; Edwards and Ward 2004; Kulik et al. 1990; Li 2026. Distinct sources: 66, all cited; about 15 carry it.

**Strongest evidence.** A metacomprehension meta-analysis (mostly laboratory studies of young adults reading texts) plus observational and one controlled study of undergraduates on definitions and proofs. On reach and debts, only design work, formalisation practice and argument.

**Conflicts.** Field G's 'against' targets self-judgement alone opening a unit, which the wording excludes. Fields C and F question 'rare' from research and formalisation practice, not learners; nothing supports 'rare'.

**Settle by.** Owner ruling on the lock and the reach rule (Q37, Q38); research on checking a statement's intelligibility for proof-level definitions; then a prototype.

**Skeptic's objections.** 1 raised (minor, six parts), accepted. The reach rule's content left to test; 'carries the risk of its source' dropped; 'how rare' left open; confidence lowered to low (the intelligibility clause alone would be medium).

*Added after the critic.* Field I's I6 (a lock as a recommendation) and field P's P11 bear on H15 and belong in its basis; the accessibility conflict noted under H5 applies here too.

### H16. Computed curricula; Math Academy's principles

*Hypothesis:* Curricula are recommendations computed for a chosen depth, breadth and time, such as the equivalent of an honours degree with extra sections per branch and extra branches. Paths are built with Math Academy's pedagogical principles and others.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** Computing from present knowledge has weak support. In one study of 55 Dutch vocational trainees, adapting task difficulty raised test scores, while choice within the system's shortlist did not (Corbalan 2008). Help should fade with expertise (Kalyuga 2003, 2007). No source compared computed with free choice, and nothing supports computing from traits. On Math Academy's principles there is no evidence either way for proofs or this audience, and its maker withholds implicit review in proof mathematics. Interleaving is positive on average (Brunmair–Richter 2019; a 2020 school trial), but a year-long school trial (2023) found no effect and harm for higher achievers. "Honours degree equivalent" is unvalidated (Bosch 2021). Nothing studied the fixed audience. 73 distinct sources; about 14 carry it.

**Sharpened wording:**

> Curricula are recommendations computed from the learner's present knowledge, not from traits, for a chosen target, depth, breadth and time; the equivalent of an honours degree is a reference still to be defined, not a validated target. Paths draw on learning-science strategies with their limits stated, including that interleaving showed no effect and harm for higher achievers in one year-long school trial. Math Academy's principles have no evidence either way on proof material, and its implicit review, which its maker withholds in proof mathematics, is not relied on there.

**Basis.** Reports and findings: Sc (Q/Separate elements first, Q/Learner control); CS (F13); A (A6, A7, A14); B (B15, B17); E (E8, E9); F (LS1, LS2, LS5, LS13); G (G10, G11); I (I6, I9); P (P1, P2, P3); EX (F5, F10); R (F8, F11). Key sources: Corbalan 2008; Kalyuga 2003 and 2007; Brunmair and Richter 2019; Rohrer et al. 2020; KGLH 2023; Bosch et al. 2021. Distinct sources: 73, all cited; about 14 carry it.

**Strongest evidence.** One small controlled study of adaptive selection with vocational trainees; expertise-reversal and interleaving studies on non-proof material; the maker's own account of Math Academy, read in part.

**Conflicts.** Clause 1 is narrowed to present knowledge; clause 2 (Math Academy) has no evidence either way. EX and G's 'against in part' rests on absence plus mixed interleaving results: mixed, not against.

**Settle by.** Research (a teardown of Math Academy's proof courses); then a prototype comparing computed recommendations with a good fixed sequence on proof material; then an owner ruling on the honours-degree reference.

**Skeptic's objections.** 2 raised (both major), accepted, one in part. Corbalan 2008 no longer said to beat learner choice; the statement now says outright that there is no evidence either way on Math Academy's principles; 'sharpened' kept.

*Added after the critic.* Field J's J3 (Butler 2015, a computed against an expert-authored progression in a mathematics puzzle game; engagement only) belongs in the basis of H16 and H23. Field L, the owner's interview, is the first-hand route to Math Academy.

### H17. Progress on connections; thicken first

*Hypothesis:* Progress is recorded on connections between units, not only on units. The system thickens understanding before it extends it, and the learner sets that balance within a recommended band.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** Recording on connections is not refuted, but it must rest on work on tasks that need both units. Direct link measures reach association only, and a number per connection needs many items (Trumpower 2010, Evans–Jeong 2023, Shavelson 1993, Sinharay 2010). On "thicken before extend" the evidence is mixed and indirect. Depth of original learning predicts retention (Bahrick). Small uncontrolled observations show a special case met first carried into the general notion (Hamza 2012, Berger 2021, Cheshire 2017), and theory (Harel–Tall 1991) suggests forms that do not generalise interfere. No study varied thickening or compared orders. The band rests on one abstract (Kirk-Johnson 2019). Nothing studied the fixed audience. 51 distinct sources; about 15 carry it.

**Sharpened wording:**

> Progress is recorded on connections between units, not only on units, as evidence from work on tasks that need both units rather than as direct ratings of links. Whether the system should thicken before it extends, and in what forms a special case is thickened, is to be tested; the learner sets the balance within a recommended band whose range has no evidence yet.

**Basis.** Reports and findings: Sc (Q/Comparison, 3.1.5 b2, 3.1.17 b1-b2, 3.1.18 b1-b3); CS (F3, F6, F8); A (A1, A4, A12, A15); E (E10, E22); G (G2, G3, G15); I (I7); K (K13); O (O6, O7, O9); P (P2, P4). Key sources: Trumpower 2010; Shavelson 1993; Bahrick 1984; Hamza 2012; Berger 2021; Harel and Tall 1991; Kirk-Johnson 2019. Distinct sources: 51, all cited; about 15 carry it.

**Strongest evidence.** Correlational and generalizability studies of link measures; long-term retention studies; small uncontrolled observations of mathematics undergraduates and graduate students.

**Conflicts.** Fields O and G mark 'against in part', both at readings: G against a number per connection taken from direct link measures; O's is conditional on thickening in forms that do not generalise, which is theory. The thickening clause is unsettled; the verdict is 'sharpened' only through the record clause.

**Settle by.** Research (follow-ups to fields O and G on special-case interference and on measuring connections through tasks); then a prototype comparing orders and forms of thickening.

**Skeptic's objections.** 2 raised (1 major), accepted. The draft's 'against in part' became 'sharpened'; populations corrected; the untested 'forms that carry over' removed from the wording.

*Added after the critic.* Field C's C21 and C22 (an open queue felt as 'eternal debt'; testimony) and field F's row (Math Academy holds the balance as a share of tasks; a product precedent with no outcome data, a weak sharpening) belong in the basis.

### H18. Finding theorems for oneself

*Hypothesis:* A learner may choose to find some theorems for themselves before being shown them. The system recommends which.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** No study tested adults attempting theorems before their proofs, choosing which, or any rule for recommending which. The nearest controlled evidence (school concepts; order set by experimenters) is two meta-analyses: attempting first, then being taught, beat teaching first (Sinha & Kapur 2021: g = 0.36; 0.25 in randomised comparisons), while discovery with no teaching lost (Alfieri et al. 2011: d = -0.38). One randomised study found the benefit reversed for learners with more prior knowledge (He et al. 2025; small effects, near transfer). The best-specified machine criterion for choosing, 'hard but within reach', is untested on learners (Poesia 2024). Moore-method and Moscow testimony supports attempts as an option, costing coverage; in Moscow a person checks before a finding counts.

**Sharpened wording:**

> A learner may choose to attempt some theorems before being shown them. Every attempt ends with the full proof shown; the attempt never replaces the showing. Building the teaching on the attempt, and offering clues and prompts to explain along the way, are design choices to test, not established gains. Unless the learner's proof is judged, the profile records an attempt, not a finding. The system recommends which theorems, by a rule still to be tested (one candidate: hard but within reach). The benefit may shrink or reverse as the learner's prior knowledge grows.

**Basis.** Reports and findings: Sc (3.1.7, 3.1.10, 3.1.11, 3.1.14); CS (F7); A (A9, A10); B (B13); C (C7, C15, C17, C18, C22, C23); E (E11, E13); F (LS10, LS12, LS14); G (G16); H (AI3, AI5, AI6, AI10); I (I8); J (J5, J9); N (N7); JP (F7); EX (F16); R (F2, F11, F12). Key sources: Sinha and Kapur 2021; Alfieri et al. 2011; He et al. 2025; Poesia 2024; Kumar et al. 2023/2025; Gajos 2022. Distinct sources: 13 that carry the verdict, 3 of them the controlled core.

**Strongest evidence.** Two meta-analyses of controlled studies on school concepts with experimenter-set order, and one randomised study of 505 science undergraduates. No proofs, no self-chosen attempts, no self-directed adults.

**Conflicts.** Field EX's prior-knowledge leg is unsettled and kept as a caveat, since it bears on an audience whose knowledge grows. Field C's testimony that finding works for experts stands against He 2025, unresolved.

**Settle by.** Research: read the two meta-analyses for adult and prior-knowledge moderators and search for proof-level attempt-first studies; then a prototype offering optional attempts, recording clues taken, and comparing rules for recommending which theorems.

**Skeptic's objections.** 4 raised (all minor), accepted. The confounded 0.56 against 0.20 moderator dropped; the prior-knowledge leg recorded as unsettled; 'the system recommends which' restored with 'by a rule still to be tested'; the count cut to 13 carrying sources.

### H19. Hours in Archē; learner always chooses

*Hypothesis:* The hours of study are spent in Archē itself. The interface stays out of the way, and the learner can always choose what to study.

**Verdict:** against in part. **Confidence:** low.

**Statement.** Nothing studied where self-directed adults' hours of mathematics go. Two clauses meet evidence against them on readings the wording allows. 'Can always choose', where it covers review: in controlled studies of non-mathematics students, learners dropped items after one correct recall and judged massing better than spacing, though spacing helped 90% of them (Kornell & Bjork 2007; Kornell 2009 via Bjork et al. 2013). 'Stays out of the way', for rule-checked proof entry: in one introductory cohort 63% did not find entry easy and 73% spent more time (Carl et al. 2022). Choice of topic is harmless on average (Karich et al. 2014, abstract). Evidence on hours (testimony) and prompting (Gick & Holyoak 1983; Gentner et al. 2003) only narrows.

**Sharpened wording:**

> Most hours of study are spent in Archē, and learners are expected also to use people outside it to choose, judge and keep going. The interface is quiet (no nagging reminders). Prompts to compare and connect at chosen moments, and a computed default or shortlist for what to study, are untested proposals to prototype. Proof entry costs as little as the check allows; rule-checked formal entry is a known burden for beginners. The learner can always choose what to study, but review of what was learned is scheduled by the system and not left to the learner's judgement alone; whether 'always choose' covers review and method is an owner ruling.

**Basis.** Reports and findings: Sc (R/Dialogue, R/Self-explanation, R/Groups, Q/Learner control); CS (F11); A (A5, A6); B (B3, B13, B16); C (C7, C8); F (LS3, LS11); H (AI2, AI8, AI11, AI23); I (I2, I6, I7, I10, I11, I12, I13, I14); J (J11); K (K11, K12); M (M7, M10); N (N8, N9); O (O2, O5, O6, O10); P (P3, P7, P8, P9, P10); JP (F8, F10, F12); EX (F9, F10, F15); R (F1, F2, F7, F8, F9, F10, F11, F13, F14). Key sources: Kornell and Bjork 2007; Kornell 2009 (via Bjork et al. 2013); Carl et al. 2022; Karich 2014; Gick and Holyoak 1983; Gentner et al. 2003. Distinct sources: 15 that carry the verdict (85 cited).

**Strongest evidence.** Controlled studies of non-mathematics students for review choice (Kornell and Bjork 2007, read in full; Kornell 2009 and others known through the Bjork et al. 2013 review; Kirk-Johnson et al. 2019, abstract only). One introductory cohort's self-report for proof entry (Carl et al. 2022, read in part). Testimony and observation on hours. The learner-control meta-analysis (Karich et al. 2014) was read as an abstract only.

**Conflicts.** Seven reports against in part, five sharpen. One test per leg: hours and prompting are sharpenings; review choice and proof entry are against in part.

**Settle by.** Owner ruling on whether 'always choose' covers review and method; then a prototype logging where hours go and what learners choose, testing prompted comparison and proof-entry cost; research on how self-directed adults use people outside a platform.

**Skeptic's objections.** 5 raised (all minor), accepted, one in part. The tally corrected; the review-choice leg found firmer than drafted; prompts and a computed default marked untested. Rejected: that proof entry is the only leg resting on the wording.

*Added after the critic.* Teacher-and-peers' R F12 split by motivation (company helped the less motivated and cost the more motivated time; one randomised study, Zhou 2023, plus testimony; low confidence) bears on H19's 'people outside it'.

### H20. System checks proofs and recognises techniques

*Hypothesis:* When a learner enters a proof, the system checks it, recognises its techniques and shows other approaches. Over time it notices what the learner leans on and widens their repertoire.

**Verdict:** against in part. **Confidence:** medium.

**Statement.** 'Checks it' holds for proofs entered formally or in a controlled language (introductory cohorts), which certify only the formal statement and cost effort. For free prose it fails as a present capability: on over 1,300 model-written university proofs, frontier judges passed 38-46% of those experts failed and failed 5-12% of those passed (QEDBench); on pupils' examination work, judges matched an expert at most 38% of the time, against 82% between humans (Mao et al. 2026). Whole-proof error rates of prose judges on learners' proofs are unmeasured. Technique recognition is unmeasured on proofs. On the most complex tasks feedback barely raised performance (Kluger & DeNisi 1996: d = .03). Nothing studied the fixed audience.

**Sharpened wording:**

> When a learner enters a proof in a formal or controlled language, the system checks it and shows back what was certified. A proof in free prose gets a verdict only from a judge whose whole-proof false-pass and false-fail rates have been measured on Archē's learners' proofs. Until then a machine reading is a flag for the learner to weigh, never a verdict of 'correct'. The flag can itself be wrong in either direction: lenient on gaps, or strict on valid routes that differ from the stored proof. The learner can contest any rejection. Feedback gives the logical reason and concerns the task; checking alone is not expected to widen a repertoire. Recognising techniques, showing other approaches and noticing what a learner leans on (computed per area and recent window, never stored as a type) are features to prototype and measure, not assumed.

**Basis.** Reports and findings: Sc (Summary 4c, R/Tutoring, Q/Proof study); CS (F7, F13); A (A11, A14); B (B3, B8, B13, B14, B16); C (C10, C13, C19, C20); D (D1, D2, D5, D8, D16, D18); E (E20); F (LS1, LS5, LS6, LS14); G (G13, G16, G17, G18); H (AI16, AI19, AI20, AI21, AI22); I (I3, I5, I14); J (J1, J5, J7, J8, J9, J11, J12); K (K3, K5, K8, K9, K11, K12); M (M3, M8, M10); N (N1, N2); O (O4, O5, O10); P (P6, P7); JP (F1, F2, F3, F4, F5, F8, F9, F10, F11); EX (F2, F9); R (F1, F2, F3, F4, F5, F10, F11, F12, F13, F14). Key sources: QEDBench (Gonzalez et al. 2026); Mao et al. 2026; Mahinpei et al. 2026; LeanSide (Guo et al. 2026); Carl et al. 2022; Kluger and DeNisi 1996. Distinct sources: 15 that carry the verdict (about 130 cited).

**Strongest evidence.** Expert-graded benchmarks of AI judges on model-written proofs (QEDBench, Gonzalez et al. 2026, read in part by judging proofs); a few small studies on learners' work (Mao et al. 2026, read in part; Mahinpei et al. 2026, 30 scripts, read in full by judging proofs and field H); introductory cohorts for formal entry (Carl et al. 2022, read in part); feedback meta-analyses not on proofs; one indirect study of technique labels on contest answers.

**Conflicts.** The thirteen reports that sharpen H20 agree that checking holds only for formal entry. Five are against in part: ai-in-learning, engineering, exercises and judging proofs on free-prose checking or the technique clause, and motivation (field I) on 'widens their repertoire'. Abstraction is consistent but untested, and the case study is mixed. Errors on learners' work run both ways (one judge stricter; 72% of another's large disagreements lenient).

**Settle by.** Prototype with a seeded test set measuring any judge's whole-proof false-pass and false-fail rates on Archē's learners' proofs, with recourse for contested rejections; owner ruling on the standard of rigour and on the conflict with proposal P3; research on recognising techniques in learners' proofs; prototype of the 'leaning' measure.

**Skeptic's objections.** 5 raised (1 major), all accepted. Judges on learners' work added (Mao 2026 and others), so only whole-proof error rates of prose judges on learners' proofs are said to be unmeasured; the false-pass ranges reconciled as one measurement; Kluger and DeNisi added; the wording now lets learners contest a machine flag that may err either way.

*Added after the critic.* The evidence on checked entry comes from introductory courses (level dependence, also for proposal P8); field J's J12 found weak transfer from checked entry to paper proofs in one course; and every study of checker limits had a grade at stake (JP F12). Follow-up 10 searches further.

### H21. Uploads as evidence or target

*Hypothesis:* A learner can upload papers, notes or a reading list, either as evidence of what they know or as a target to reach, optionally by a date.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** No source studied uploads, reading lists as evidence, or the fixed audience. Indirect evidence narrows 'as evidence of what they know': readers ranked their understanding of short texts barely above chance (Yang et al. 2023, mostly laboratory); machine tagging of items to knowledge components was unreliable (Moore et al. 2024; Wang et al. 2025); Math Academy's makers bar learners from editing the profile because learners 'massively overestimate self-reported knowledge' (testimony). By inference, an upload shows exposure, not knowledge. On dates, one field experiment, results tables not read, reports that self-set deadlines did not raise undergraduates' completion and lowered it for those who overrated their self-control (Bisin & Hyndman 2014).

**Sharpened wording:**

> A learner can upload papers, notes or a reading list. As evidence, an upload records exposure, not knowledge: it is parsed by machine, confirmed by the learner, and moves the profile only through later work or examination. As a target, it sets a goal, optionally by a date. The date stays optional and is tested against its absence, since a self-set date may hurt learners who overrate their self-control. How a dated target shows hours (against P7) is an owner ruling.

**Basis.** Reports and findings: Sc (3.1.15 b1); CS (R15); F (LS4); G (G9, G12); H (AI11, AI16); I (I1, I11). Key sources: Yang et al. 2023; Moore et al. 2024; Wang et al. 2025; Bisin and Hyndman 2014; Harkin et al. 2016. Distinct sources: 8 that carry the verdict.

**Strongest evidence.** Indirect only: a metacomprehension meta-analysis, machine-tagging studies, maker testimony, and one field experiment on deadlines whose results tables were not read.

**Conflicts.** Fields G and I are against in part. G's is, in its own words, its own inference, and reaches the same rule as the sharpening reports (an upload shows exposure, not knowledge). I's concerns the date; Harkin 2016 points the other way for monitoring against a goal, so the date leg is unsettled and carried as a caution.

**Settle by.** Owner ruling on how much weight an upload carries and on dated targets against proposal P7; then a prototype that parses uploads, confirms with the learner and tests the optional date; research reading Bisin and Hyndman's results tables.

**Skeptic's objections.** 3 raised (1 major), all accepted. The draft's 'against in part' became 'sharpened'; the maker's testimony added; the unread tables flagged.

*Added after the critic.* Conway 1991 (mature part-time students under-estimated what they had kept) and Fisher and Keil 2015 (adults over-rated their ability to explain their former major) bear on uploads as evidence of past study; self-report about past study errs in both directions.

### H22. Faithful knowledge profile with confidence

*Hypothesis:* Archē keeps a faithful picture of each learner's actual, present knowledge, with stated confidence. It starts from what the learner reports and an entrance examination, and is redrawn from their work.

**Verdict:** against in part. **Confidence:** medium.

**Statement.** Twenty reports bear on H22; none studied the fixed audience. One clause goes against the evidence, for now: a stated confidence for proofs written in prose and judged by a machine or by the learner. No proof judge's confidence has been checked against human labels, AI graders agreed poorly with teaching assistants on undergraduate proofs, and in one study learners' self-rated understanding of proofs correlated negatively with comprehension. Elsewhere the evidence sharpens: what the learner reports is weak evidence, so it is a labelled, low-weight record; confidence will stay wide for years with few learners per item; no outside criterion is yet validated, though delayed unaided work on fresh items is the most direct. The entrance examination is untested.

**Sharpened wording:**

> Archē keeps dated, revisable records of each learner's evidence, by unit and facet (read, followed, produced, used unprompted), each tagged with how it was obtained (item form, cues, help or AI assistance, how it was judged), with 'no evidence' an explicit state; any 'held' level is derived from these records and is provisional. What the learner reports, and work done with help, are stored as labelled, low-weight records and do not by themselves raise an entry; credit comes from later unaided work on unseen variants, including proofs written without the checker. The entrance examination is part of starting rather than optional (an untested inference); how many entries it reaches, and how the rest are inferred, is to be measured. Stated confidence is the system's own checkable estimate, expected to stay wide for years. For a proof written in prose it is given only once the judge's error rates on comparable learner proofs and the base rate of flawed submissions are known (necessary, not sufficient); until then a machine verdict on a typed prose proof flags issues for the learner or a person and does not write to the profile on its own. The exceptions are a formal check (which certifies the formal statement, not the idea or the paper proof) and a narrow per-item grader trained on hundreds of labelled proofs. Whether the profile is faithful is checked against delayed unaided performance on fresh items from task families the profile did not use, and against blind, pooled expert judgement, each validated in Archē's own population.

**Basis.** Reports and findings: Sc (R/Testimony, 3.1.5 b1-b3, 3.1.11 b1-b2, 3.1.15 b1-b3, 3.1.16 b1-b3, 3.1.17 b1-b3, 3.1.18 b1-b3, 3.1.19 b2, 3.1.20 b1-b2, 3.1.21 b2, 3.1.22 b3); CS (F6, F7, F13, section 6 H22 row, entrance examination and P2); A (A2, A3, A4, A5, A11, A16, A17); B (B2, B3, B4, B5, B6, B7, B13, B14, B17); C (C3, C19, C20, C21); D (D7, D8, D9, D10, D15, D18); E (E22); F (LS3, LS5, LS10, LS11, LS12, LS13); G (G1, G2, G3, G4, G5, G6, G7, G8, G9, G12, G13, G14, G16, G17, G18); H (AI1, AI3, AI4, AI5, AI6, AI9, AI11, AI16, AI19, AI20, AI21, AI22, AI27); I (I1, I3, I5, I7, I10); J (J1, J4, J5, J8, J11, J12); K (K5, K8, K10); M (M3, M6, M10); N (N1, N2, N8); O (O3, O6); P (P1, P2, P3, P4, P5, P6, P8, P9, P10, P11); JP (F1, F5, F6, F7, section 5 H22 row); EX (F1, F4, F5, F6, F8, F9, F11, F12, F13, F14); R (F4, F5, F6, F8, F10, F12, F13, F14). Key sources: Yang et al. 2023; Fuller 2011; Inglis and Alcock 2012; Mahinpei et al. 2026; Open Proof Corpus 2025; Shavelson 1993; Rozenblit and Keil 2002. Distinct sources: 158, all cited (168 keys less 10 merges; the critic finds QEDBench counted twice, so at most 157); about 11 bear on the clause that goes against.

**Strongest evidence.** For the clause against: benchmarks of AI proof judges, one 30-submission course study (Mahinpei 2026, read in full by judging proofs and field H), studies of learners judging proofs, and one conference paper on self-rated proof understanding (Fuller 2011, read in full by field B; r = -0.54 and -0.185). For the sharpenings: metacomprehension (Yang et al. 2023, read in full by field G), generalizability studies (one, Norman 2006, read from its abstract only) and simulations, mostly young adults, pupils and undergraduates.

**Conflicts.** One rule for H22 to H24: an 'against' that holds only under a reading not in the text counts as sharpening. Judging proofs' unconditional 'against, for now, for proof evidence' is kept, limited to prose proofs judged by a machine or the learner.

**Settle by.** Research (field G on learners' self-assessment of proofs; judging-proofs on judges' error rates and base rates; field G on the reach of an entrance examination); then a prototype whose profile entries are checked against delayed unaided tasks on unseen variants and blind pooled expert judgement.

**Skeptic's objections.** 7 raised (1 major, partly accepted), all accepted. The 'against' narrowed to one clause; outside criteria named; the entrance examination addressed as untested; the negative correlations attributed to Fuller 2011; the narrow per-item grader excepted; the basis rebuilt.

*Added after the critic.* Fisher and Keil 2015 and Conway 1991 (self-report on past study errs both ways); age evidence as nearest-population sources at their read status (Kornell et al. 2010, 48 older adults, read in part; Maddox and Balota 2015, read in part; Beier and Ackerman, abstracts); and a cross-cutting conflict: calibrated confidence needs data pooled across many learners, which a small audience and proposal P1 may not allow ([Owner rulings](#owner-rulings-the-round-says-are-needed)).

### H23. One engine: keep, deepen, expand

*Hypothesis:* One engine reads the profile against the library: first to prevent un-learning, then to deepen and further understanding, then perhaps to expand it.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** No report tested H23's priority order or an engine doing these jobs. Meta-analyses support spaced retrieval against forgetting for words and prose; in mathematics, controlled gains were small and uneven (undergraduate procedures), and long retention of school mathematics rests on cross-sectional studies, one known second-hand. Nothing covers proofs, where 'forgotten' has no defined event. The form of review is open: in one experiment identical and isomorphic re-testing both failed to beat restudy, and protection by later use rests on makers' associations. Routing on present knowledge beat no adaptation but beat a good fixed sequence only once. Long absences need a way back. Nothing goes against H23 as worded; most of it is untested.

**Sharpened wording:**

> One engine reads the profile (present knowledge, not declared traits) against the library by stated, testable rules: first it keeps what the learner holds, scheduling review by unit kind and the learner's own history on that unit and recovering from absences of weeks without a wall of overdue review; then it deepens; then perhaps it expands. The form of review (repeating an item, a new variant, a rebuild from the idea, or later use of the unit) is left open, to be tested; because a repeated success on the same item is probably weaker evidence that the unit is held (an inference, untested), each review records whether the item or a variant was met before. For proofs, 'un-learning' must first be defined as an observable event. The rules and the priority order are hypotheses, to be tested in a prototype against a well-designed fixed sequence as the baseline.

**Basis.** Reports and findings: Sc (3.1.5 b1, 3.1.5 b2, 3.1.5 b4, 3.1.16 b1, 3.1.17 b3, 3.1.18 b2); CS (F6, F13, section 6 H23 row); A (A1, A2, A4); B (B15, B17); C (C4); F (LS2, LS3, LS10); G (G1, G4, G6, G8, G10, G11); I (I2, I12, I13); J (J10, J11); O (O6, O7); P (P1, P2, P3, P4, P5, P7, P10, P11); EX (F3, F4, F10, F14); R (F1, F8, F10, F11, F13). Key sources: Cepeda et al. 2006; Rowland 2014; Lyle 2022; Bahrick 1984; Salden et al. 2008; Shareghi Najar et al. 2015. Distinct sources: 56, all cited in the slice.

**Strongest evidence.** Meta-analyses of spacing and retrieval on verbal material; controlled spacing studies on undergraduate procedures (small, uneven gains); cross-sectional retention studies, one known second-hand; short tutor studies. Nothing on proofs.

**Conflicts.** Field G's 'against' holds only under readings not in the text. Fields A, O and R 'support' only for facts and prose. The form of review is open (Poincaré, hedged, for rebuilding from the idea; Thurston warns rebuilt memory is lossy).

**Settle by.** Research on forgetting of proof knowledge and on forms of review (issued to field B, follow-up 5); then a prototype comparing forms of review of proofs against a well-designed fixed sequence, with delayed unaided tests and return after long absence.

**Skeptic's objections.** 3 raised (1 major), all accepted. The prescribed form of review removed from the wording; school-mathematics support marked as second-hand; a well-designed fixed sequence named as the baseline.

*Added after the critic.* Field J's J3 (Butler 2015, engagement only) and the age evidence belong in the basis: Kornell et al. 2010 (48 older adults, read in part), Maddox and Balota 2015 (read in part; word pairs) and Beier and Ackerman 2005/2006 (abstracts). Change in adults' learning of mathematics over decades is unstudied; the review scheduler faces the pooled-data conflict with proposal P1 (cold start for a small audience).

### H24. Public profiles to find partners

*Hypothesis:* A learner may make their profile public, perhaps anonymously, so that others with a matching profile can find them and talk away from the platform. This is not a first-release feature.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** No study tested matching by profile, self-selected search, or the fixed audience; the nearest evidence is thin and concerns other mechanisms. In one field experiment that randomly paired volunteers in an online course, 27 of 473 pairs met, though pairs who met gained for a week. In course meta-analyses, unstructured contact added little to learning (-0.04 to 0.22), designed tasks with a facilitator more (g about 0.5), and small groups favoured staying enrolled (d = 0.46). Amateur writers found trusted partners through public contact, with difficulty. H24 promises contact, not learning gain. The deferral is neither supported nor contradicted, and what 'matching' means is undefined.

**Basis.** Reports and findings: Sc (R/Groups, R/Testimony, 3.1.21 b3); CS (section 6 H24 row (Q81)); C (C8); I (I13, I14); J (J11); N (N9); R (F3, F7, F8, F9, F12, F13, F14, section 5.3). Key sources: Zhang, Allon and Van Mieghem 2017; Lou 2001; Springer 1999; Bernard 2009; Borokhovski 2012 and 2016. Distinct sources: 29, all cited.

**Strongest evidence.** One randomised field experiment of random pairing in an online course, course meta-analyses of small-group learning, observation of amateur writers finding partners, and mathematicians' testimony.

**Conflicts.** Field R's 'against' concerns learning gain from undesigned contact, which H24 does not claim; field I's 'against in part' was added in a correction with no finding line behind it. H24 is a permission whose purpose is contact. Nothing tested matching by profile or self-selected search; what 'matching' means is undefined.

**Settle by.** Owner ruling on whether company is a goal and what 'matching profile' means; then a prototype watching whether a cohort seeks and keeps contact through public profiles, against a designed task with a facilitator.

**Skeptic's objections.** 2 raised (1 major), accepted. The draft's 'against in part' became 'unsettled'; the range of contact effects given; the case study's design inference added.

*Added after the critic.* R F12's split by motivation (company helped the less motivated and cost the more motivated time; low confidence) weakens the case for building company in early.

### H25. Free; AI at cost; donations

*Hypothesis:* Archē is free to use. AI features that cost money are charged at cost, and the rest runs on donations.

**Verdict:** sharpened. **Confidence:** low.

**Statement.** Funding is out of scope for this wave: no report examined free use or donations, and no people were studied. Three reports sized the at-cost clause from reported costs and their own arithmetic on borrowed token counts, all from machine-written competition or research proofs: a fraction of a cent to several dollars per judged proof at 2025-26 prices, multiplied by multi-judge designs, or under $1 to about $234 a learner-year at one to three judged proofs a day. The cost of judging learners' proofs, or of Lean-backed judging, was not measured. That reliability, not price, binds is the reports' inference, as is the point that paid judging thins a non-paying learner's profile.

**Sharpened wording:**

> Archē is free to use. AI features that cost money are charged at cost, estimated per system and per date and re-estimated as prices change, counting every judging pass; the cost of judging learners' proofs is to be measured, not borrowed from benchmarks of machine-written proofs. Whether evidence that reaches the profile may depend on payment is to be ruled. Whether the rest can run on donations was not examined.

**Basis.** Reports and findings: CS (section 6 H25 row); H (AI2, AI5, AI7, AI18); K (K9, section 6 H25 row); JP (F4, F5, F11, F12); R (F3, F5, F7). Key sources: Open Proof Corpus (Dekoninck et al. 2025); Petrov et al. 2025; ProofBench 2025; a provider's price table. Distinct sources: 11 in the basis, all cited, 9 of which bear on cost.

**Strongest evidence.** Reported costs in benchmark studies on machine-written proofs and a published price table; per-learner figures are the reports' arithmetic on borrowed token counts. No people studied.

**Conflicts.** None in direction; ranges differ because systems, dates and proof levels differ. 'Sharpened' applies to the at-cost clause only; free use and donations were not examined (funding is out of scope).

**Settle by.** Research (field K re-pricing with measured token counts on learner-like proofs, including Lean-backed judging); owner ruling on whether judged evidence may depend on payment.

**Skeptic's objections.** 2 raised, accepted, one in part. 'Three reports' corrected; the verdict word kept for the at-cost clause only; figures removed from the wording; inferences labelled.

### H26. Next.js, Vercel and Neon

*Hypothesis:* New application work uses Next.js, Vercel and Neon.

**Verdict:** not examined. **Confidence:** high.

**Statement.** No report set out to examine H26: the vision statement puts the application stack out of scope for this wave, and all twenty reports are silent on it. The confidence given rates the finding that it was not examined, not the hypothesis.

**Basis.** None: all twenty report rows are silent.

**Strongest evidence.** None. Out of scope for wave 1; all twenty report rows are silent.

**Conflicts.** None.

**Settle by.** Owner ruling; out of scope for wave 1.

**Skeptic's objections.** 1 raised (a count), accepted: twenty reports, not nineteen.

### H27. Mathematics first; siblings later

*Hypothesis:* Mathematics comes first, at full depth. Sibling platforms for other fields may follow, perhaps on a shared architecture, and a standard for syncing a person's records across platforms is extracted from them later. A read-only view of "today across all platforms" is cheap; recommendations that trade off across fields are far harder.

**Verdict:** not examined. **Confidence:** high.

**Statement.** No report set out to examine H27: sibling platforms, sync and the cross-platform standard are out of scope for this wave, and all twenty report rows are silent. The case study only touched 'at full depth': one theorem at full depth brought a 46-unit cut, 56 neighbour cells, choice principles and a question independent of the usual axioms. That shows what full depth costs, not whether mathematics should come first. The confidence given rates the finding that it was not examined, not the hypothesis.

**Basis.** None: all twenty report rows are silent.

**Strongest evidence.** None. The case study touched 'at full depth' only: one theorem at full depth brought a 46-unit cut, 56 neighbour cells, choice principles and a question independent of the usual axioms, which shows what full depth costs, not whether mathematics should come first.

**Conflicts.** None.

**Settle by.** Owner ruling; out of scope for wave 1 (sibling platforms, sync, the cross-platform standard).

**Skeptic's objections.** None raised.

### P1. No points, streaks or comparison

*Proposal:* There are no points, streaks, leagues or leaderboards, and nothing compares one learner with another.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** Evidence points both ways; none studied the fixed audience. For P1: expected tangible rewards undermined interest in interesting tasks (evidence on points and displays is weaker and mixed); running counts of one's own output lowered enjoyment; streaks and badge thresholds pulled effort to the counted act; a quoted Moscow participant said ratings can demotivate the weaker half, though the authors say ratings arise naturally with sheets. Against: streak messages raised Peruvian pupils' scores over six weeks (1,503 of about 60,000 tested; arms not significantly different), with no harm from breaks; points for returning raised gym visits; gamified courses raised cognitive outcomes. Owner rulings: whether computing normed learner parameters, shown to no one, counts as comparing, and whether comparative judgement fits.

**Basis.** Reports and findings: Sc (3.1.21 (why not a field), 3.2.10); CS; A (A11); C (C11, C23); F (LS2, LS12); G (G3, G6, G10, G14, G18); H (AI6); I (I1, I2, I3, I4, I5, I13); J (J11); P (P5, P9); EX (F6, F12); R (F4, F7, F9, F12, F14). Key sources: Deci et al. 1999; Etkin 2016; Aulagnon 2024; Milkman 2021; Sailer and Homner 2020. Distinct sources: 38, all cited; 15 bear directly.

**Strongest evidence.** Controlled evidence both ways: a disputed rewards meta-analysis and a study of counts (adults, leisure tasks) for P1; a streak-message field trial with pupils, a gym megastudy and a gamification meta-analysis against.

**Conflicts.** Field I calls it 'mixed' and 'a bet, not a finding'; field G is against in part on practice and testimony (cohort-normed tests, comparative judgement); others lean for it on weak evidence. Field P's flag was read as a ruling (computing normed parameters against showing them). Scouting notes that long-lived study communities are partly held by standing and public completion.

**Settle by.** Owner ruling on whether computing normed learner parameters, never shown, or comparative judgement against reference works, breaks P1; then a prototype with the audience over months measuring persistence and enjoyment.

**Skeptic's objections.** 1 raised (minor), accepted; the corrections weaken both sides, so the verdict stays.

### P2. Profile only from ordinary work

*Proposal:* After the entrance examination the profile is drawn only from the learner's ordinary work, and it shows where it does not know.

**Verdict:** against in part. **Confidence:** low.

**Statement.** Against the reading of 'only from ordinary work' as the learner's own practice taken at face value; the clause 'shows where it does not know' is supported in direction. In a controlled school trial, AI-assisted work overstated later unaided skill; in one observational study (23 prospective teachers, linear algebra), 53 of 59 LLM-required submissions reproduced the AI's output. Performance during acquisition misleads, so delayed, varied items are needed; self-judged proofs are weak evidence; reading proofs does not vouch for producing them. ALEKS, the Dutch progress test and the Moscow sheet classes added dedicated checks, though nothing shows those are necessary. If the owner rules (Q78) that system-chosen delayed items are ordinary work, the verdict becomes 'sharpened'.

**Sharpened wording:**

> After the entrance examination the profile is drawn from the learner's work, including delayed and varied items the system chooses; each piece of evidence records its form (recognised, followed, produced), whether it was assisted, and whether it was self-judged, and only unaided, delayed evidence raises a claim of production. The profile shows a distinct 'no evidence' state where it does not know.

**Basis.** Reports and findings: Sc (R/Testimony, 3.1.11 b2); CS (F6, F13); A (A1, A2, A3, A4, A5, A17); B (B5, B16, B4, B6, B11); C (C3, C21); E (E22); F (LS2); G (G1, G2, G3, G4, G5, G9, G10, G12, G14, G16); H (AI1, AI3, AI4, AI8, AI9, AI21); N (N2); P (P2); JP (F7, F12); EX (F1, F14, F15); R (F4, F5, F6, F12). Key sources: Bastani et al. 2025; Kontorovich 2026; Soderstrom and Bjork 2015; Fuller 2011; Cosyn et al. 2021. Distinct sources: 53, all cited; about 15 carry it.

**Strongest evidence.** One controlled field trial with high-school pupils (Bastani et al. 2025; main text read in full, supplement not read); studies of learning-phase against delayed performance with undergraduates; observation of long-running assessment systems. The controlled evidence is carried by reports that call P2 sharpened.

**Conflicts.** Nine reports sharpen, three are against in part (on inference, practice and testimony). The disagreement is mostly over what 'ordinary work' covers (Q78).

**Settle by.** Owner ruling on Q78; then a prototype testing whether learners treat such probes as examinations.

**Skeptic's objections.** 3 raised (2 major), all accepted. Field B recounted as sharpening; confidence lowered from medium to low; one study's population corrected.

### P3. AI spent at authoring, not at use

*Proposal:* AI is spent when a unit is made, not each time a learner acts, so an ordinary sitting needs no live AI.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** Prepared material is supported where it does the work: reading, rule-checked items, hint ladders and one-off self-explanation training need no live AI. On learning, evidence is two-way and thin: in a school trial prepared hints did worse than live tutoring a person supervised; in a proof course, live AI raised homework but not unaided exam scores (the control could use outside resources); with 92 online adults, model-fed explanation left post-test accuracy unchanged; its one transfer gain was against no self-explanation. Whether a sitting judging a learner's prose proof, or asking adaptive follow-ups, can be ordinary without a model at use is a conflict with H20 for the owner to rule, not a finding. No study is on the fixed audience.

**Basis.** Reports and findings: Sc (3.1.11 b1-b2); CS (F6, F7, F11, F12); A (A8, A10); B (B3, B13, B16, B2); C (C8, C10, C11, C14, C16, C17, C18, C19, C20); E (E8, E19); F (LS6, LS7, LS10); G (G13, G16, G17); H (AI1, AI2, AI3, AI4, AI5, AI6, AI7, AI8, AI9, AI10, AI11, AI12, AI15, AI18, AI19, AI20, AI23); J (J1, J3); K (K5, K7, K9, K10, K11); M (M1, M2, M3, M4, M9); N (N4, N8); JP (F4, F5, F11, F12, F1); EX (F2, F3, F8, F10, F11, F13); R (F2, F3, F4, F5, F11). Key sources: Eedi 2025; Chen 2026; Chen E 2026; Hodds et al. 2014; Kestin 2025. Distinct sources: 84, all cited; about 16 carry it.

**Strongest evidence.** Three small controlled studies pulling different ways (pupils with supervised AI tutoring; a proof course with staggered access; 92 crowdworkers, one session) and the self-explanation training studies of one group.

**Conflicts.** The 'against in part' rows rest on inference or testimony; field K says reliability, not cost, is the reason. Whether a sitting that judges a prose proof can run without a model is a conflict with H20, not a finding.

**Settle by.** Owner ruling on whether a judged proof sitting is ordinary and whether a prepared model run locally counts as AI at use; research on judges (H20); then a prototype comparing prepared and live help on proofs.

**Skeptic's objections.** 2 raised (1 major), accepted. The draft's 'against in part' became 'unsettled', since the prose-proof clause rests on a conflict between two hypotheses, not on evidence; the draft's sharpened wording dropped.

### P4. Three visible content states

*Proposal:* Content has three visible states: draft, machine-checked, and reviewed by a human.

**Verdict:** against in part. **Confidence:** medium.

**Statement.** Visible states are supported; three states, each a label on a unit, are not. 'Machine-checked' certifies only a formal statement or proof: it says nothing about whether that statement matches the sentence the learner reads, about the taught proof when the library proves it otherwise, or about prose, explanations and techniques. Audits found unfaithful formal statements (at least 14% of a reviewed research set; up to about 40% in older benchmarks), and experts agreed only moderately on fidelity. 'Reviewed by a human' is rarely a line-by-line check and mathematicians disagree on validity, so it must say who read what against which standard. Each claim needs its own state, with 'not checked' explicit. Nothing shows what learners infer from labels.

**Sharpened wording:**

> Each claim a unit makes (formal statement proved, formal statement matches this sentence, this proof formalised step by step, prose reviewed) carries its own visible state, from draft through a named check to human review; each state records what was checked, by whom or what, against which standard and with what known error, and unchecked claims say 'not checked'.

**Basis.** Reports and findings: Sc (Summary 4c, 3.1.12 b1, 3.1.22 b1-b3); CS (F1, F10, F12); B (B8); C (C6); D (D5, D16, D17, D18, D2, D8, D10, D13, D14); E (E3, E4, E5, E14, E16, E18, E19); F (LS8); H (AI12, AI13, AI15, AI17, AI24, AI25, AI26, AI27); K (K1, K2, K3, K5, K6, K7, K8, K9); M (M1, M2, M3); EX (F1, F7, F13). Key sources: Ospanov 2025; Poiroux 2025; Lu 2024; Greiffenhagen 2024; Inglis 2013; Wingen 2022. Distinct sources: 53, all cited; about 17 carry it.

**Strongest evidence.** Expert audits of formal statements (Ospanov 2025 and Poiroux 2025, each read in part), a fidelity-rating study with three Lean experts (Lu 2024, read in part), observation of refereeing (Greiffenhagen 2024, read in full by field D), and a judgement study of mathematicians (Inglis 2013, read in full by judging proofs, in part by fields B and H). Label studies only with non-mathematics online panels (Wingen 2022, read in part; Pennycook 2020, abstract only).

**Conflicts.** Fields E and K say against as written, D against a reading, six reports sharpen, EX and C support visibility and human review. All agree states should be visible; they differ only on whether states per claim still count as 'three'. The audit figures differ by definition and stage, so no single rate should be quoted.

**Settle by.** Owner ruling on what each state may claim (field K proposes one; follow-up 1); research measuring each check's error on Archē's own units; then a prototype on what learners infer from labels.

**Skeptic's objections.** 1 raised (minor), accepted: one paper cited under three keys is counted once.

### P5. One unit, one kind; computed lesson

*Proposal:* A unit is one thing of exactly one kind; explanations, worked examples and exercises are attached to units; a lesson is computed for each learner from what is within reach.

**Verdict:** against in part. **Confidence:** low.

**Statement.** Against the clauses 'exactly one kind' and 'attached to units'; the computed lesson is supported in direction only. On the one theorem designed, a technique that is also a theorem broke 'one kind', explanations attached to proofs or connections, worked examples to pairs, exercises to several units, and a lesson could not be computed without preferences that do not exist. Working libraries tag exercises and examples as items of their own and hold other kinds of record; 'X explains Y' is a connection, not an attachment. Routing by present knowledge beat no adaptation in controlled studies, read mostly as abstracts and second-hand accounts that disagree on one result, and not clearly a good fixed sequence.

**Sharpened wording:**

> Units are typed records; explanations, worked examples and exercises are records linked to one or more units or to connections between them; a lesson is assembled for each learner from what is within reach, with any connecting text it adds treated as new content to check.

**Basis.** Reports and findings: Sc (Q (why not added), Q/Connecting text, Q/Reading order); CS (F2, F3, F5, F11, F13); A (A7, A8, A9, A15, A16); B (B1, B2, B3, B10, B12); C (C14, C19); D (D11, D3, D2, D7, D8, D15, D18); E (E5, E6, E14, E15, E16); F (LS1, LS8, LS9); G (G7); J (J2, J3); K (K13, K14); M (M4, M6, M7); N (N1); O (O1, O2, O4, O10); P (P2); EX (F15). Key sources: Kalyuga and Sweller 2004 and 2005; Salden et al. 2008; Stacks, Mathlib and pi-Base observed; the case study. Distinct sources: 68, all cited; about 23 carry it.

**Strongest evidence.** Controlled studies of knowledge-based routing (Kalyuga and Sweller 2004 and 2005, read as abstracts, with second-hand accounts of the 2005 result that disagree; Salden et al. 2008; school pupils, military trainees, non-mathematics undergraduates); observation of working libraries; the case study's own inference on one theorem.

**Conflicts.** The case study says against (its own inference; the idea is not thereby wrong); K and C against in part; field P supports the computed lesson. The Moscow lesson is an authored sequence whose order is itself the hint.

**Settle by.** Owner ruling on whether typed records and connections are new kinds, and on the grain of a unit; then a prototype comparing a computed lesson with an authored sequence on proofs.

**Skeptic's objections.** 1 raised (minor), accepted: field G's G7 removed from the reasons for 'against'; the read status of the Kalyuga studies stated.

### P6. Checkable reasons on connections

*Proposal:* Every connection carries a specific reason that can be checked, and the library can say 'no connection is known'.

**Verdict:** sharpened. **Confidence:** medium.

**Statement.** No report goes against reasons on every connection; one small team gave 81% of edges one. But 'can be checked' holds mechanically only where a formal proof exists, and then only for that proof: formal dependencies check cited lemmas, not reasons, most compiler edges being infrastructure. Six of ten connection types in the case study needed their own form of reason. An edge could in principle also be tested against learners' pass and fail patterns, though a 1982 review found such methods inadequate. 'Uses' has several senses that must be named. Two of three 'no connection' entries in the case study were wrong, so 'no connection is known' means only that none is recorded.

**Sharpened wording:**

> Every connection has a type and a reason in the form that type requires; a reason is machine-checked only against a formal proof it names; otherwise it is a sourced or reviewed claim with its state shown, and it may also be tested against learners' pass and fail patterns once methods for that are shown to work; 'uses' states its sense; 'no connection is known' reports only what the stated sources and checks did not find.

**Basis.** Reports and findings: CS (F2, F4, F10); A (A12, A15, A16); C (C17); D (D4, D12, D14, D2, D3, D11, D13, D17); E (E4, E7, E10, E15, E16, E22); F (LS8); H (AI13, AI14, AI16, AI27); K (K3, K13); M (M5, M8). Key sources: Li 2026; Avigad 2020; Arana 2023; Metacademy; Reckase 1982. Distinct sources: 30, all cited; about 14 carry it.

**Strongest evidence.** Observation of formal libraries and reference databases, and philosophical argument on the senses of 'uses'. The learner-data route rests on one 1982 review.

**Conflicts.** All rows sharpen except field F (supports feasibility) and field D, whose flag was resolved from the text: its 'against' targets a single 'uses' edge, which P6 does not require.

**Settle by.** Owner ruling on connection types, the sense of 'uses' and the reading of 'explains'; then research on checking procedures per type, including whether learners' pass and fail patterns can test an edge.

**Skeptic's objections.** 1 raised (minor), accepted: the learners'-patterns route added, with its weakness (a 1982 review found such methods inadequate).

### P7. Hours kept out of the daily view

*Proposal:* The estimated hours between a learner and a theorem are used to choose routes and to judge the library, and are kept out of the learner's daily view.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** On keeping hours out of the daily view, evidence points both ways, none on the audience. Monitoring progress toward a goal raised attainment in a meta-analysis, mostly in health, which weighs against hiding a distance to a target; counts of output already done harmed enjoyment, which P7 does not cover; practitioners report that an open queue of owed problems is felt as 'eternal debt' (testimony). The case study infers that a dated target (H21) forces hours into view. On using hours to choose routes, every bearing report sharpens: hours are guesses; an estimate must say whether shared prerequisites count once; hours fitted under one order of problems can fail under another. No report addressed using hours to judge the library.

**Basis.** Reports and findings: CS (F8); A (A14); C (C22); E (E22); F (LS2, LS4, LS8); G (G6, G11); I (I1); P (P3, P5, P9). Key sources: Harkin et al. 2016; Etkin 2016; Koedinger 2023; Koo and Fishbach 2008. Distinct sources: 20, all cited.

**Strongest evidence.** One meta-analysis outside learning (health goals) against the display clause; one controlled study of counts (adults, leisure tasks); secondary modelling of tutor logs on hour estimates.

**Conflicts.** Field I's flag was resolved by taking its section 6 'unsettled'. The case study says P7 conflicts with dated targets (H21). Field C's 'eternal debt' testimony has no direction. Every bearing report sharpens the routing clause. No report addressed using hours to judge the library.

**Settle by.** Prototype with the audience over months comparing what the daily view shows; research fitting hours from logs; owner ruling on dated targets (H21); research on using hours to judge the library.

**Skeptic's objections.** 1 raised (minor), partly accepted: Etkin 2016 and the 'eternal debt' testimony weighed. Not accepted: a separate sharpened wording, since the item takes one verdict word and its display clause is two-way.

### P8. Alternative proofs in Archē's own Lean

*Proposal:* Alternative proofs that are formalised live in Archē's own Lean project, since the upstream libraries keep one proof per result.

**Verdict:** sharpened. **Confidence:** medium.

**Statement.** The need is supported for Mathlib: a taught proof is machine-checked only if someone formalises that proof, and Mathlib by its maintainers' stated practice keeps one proof per result; for the case study's theorem it uses ultrafilters, not the taught tube-lemma proof. The premise names 'upstream libraries' but was tested only for Mathlib: Metamath keeps a few hundred alternative proofs, and Tau Ceti and the AFP were not checked. Mathlib's Archive holds a second proof (Zagier's two-squares) but takes one only 'very very rare[ly]' and at very high standards. Each alternative needs a reviewed map from informal steps to declarations; Lean's axiom list is no test of a need for choice.

**Sharpened wording:**

> Alternative proofs that Archē teaches are formalised step-aligned in Archē's own Lean project, because Mathlib proper keeps one proof per result (other upstream libraries unchecked); each carries a reviewed map from its informal steps to declarations. Mathlib's Archive admits a second proof only very rarely, so it is at most an occasional second home.

**Basis.** Reports and findings: CS (F1); D (D5, D4, D1, D6); E (E1, E20, E21); F (LS6); H (AI23, AI24, AI26); K (K1, K2, K3, K4, K9, K14); M (M5); EX (F9). Key sources: Mathlib maintainers' forum threads; Metamath set.mm; Massot 2021; Mathlib observed at the pinned commit. Distinct sources: 29, all cited; about 12 carry it.

**Strongest evidence.** Testimony of Mathlib's maintainers and observation of the library and of Metamath. No learners.

**Conflicts.** Fields E, M and F support (E for Mathlib only); K, D, H and EX sharpen; the case study was regraded to 'touched only'.

**Settle by.** Prototype compiling one step-aligned alternative proof with its step map; research on whether Tau Ceti and the AFP keep several proofs; owner ruling on also offering alternatives to Mathlib's Archive.

**Skeptic's objections.** 2 raised (1 major), accepted. The Archive no longer offered as a route; the premise said to be tested for Mathlib only; the case study counted as touched only.

*Added after the critic.* Level dependence (what can be stated in Lean beyond the introductory level is unmeasured; follow-up 4), and judging-proofs' inference that Archē's Lean project may also need to host exercises' formal statements.

### P9. Route gaps set the build order

*Proposal:* Gaps on learners' routes to their targets set the order in which the library is built.

**Verdict:** unsettled. **Confidence:** low.

**Statement.** Too little evidence to decide. Gap-driven building worked fast once: a blueprint for one target with a finished informal proof went fully formalised in about three weeks, and Mathlib and blueprints do build from to-do lists. But a Mathlib roadmap sat untouched for a year before it was followed, Formal Abstracts stalled in design, and the Tricki's skeleton of empty pages preceded its stall; nothing tests an open-ended library or compares build orders. In the case study, gaps on routes of statements and proofs never asked for a second proof, a technique or an example, and could route round the theorem, so what a route contains decides what gaps can ask for.

**Basis.** Reports and findings: CS (F8); C (C11); E (E4, E5, E8, E9); F (LS7); K (K13). Key sources: Tao's PFR blueprint; Mathlib's Wanted folder; Formal Abstracts; Gowers 2009 and 2010. Distinct sources: 7, all cited, covering about five precedents.

**Strongest evidence.** Observation and testimony on about five precedents, all precedents rather than tests, plus the case study's inference on one theorem.

**Conflicts.** Field E calls it mixed and indirect; the other four reports sharpen without a direction. In the case study, gaps on routes of statements and proofs never asked for a second proof, a technique or an example.

**Settle by.** Owner ruling on what a route contains; then a prototype building one route's gaps.

**Skeptic's objections.** 1 raised (minor), accepted: one repository cited under two keys counted once.

## Abstraction against individual differences (fields O and P)

The vision statement says that fields O and P pull against each other: if learners' profiles matter, the steepness of the climb from examples to generalisations may have no single answer. One agent crossed the two reports, with fields A and G where they bear. The full crossing is in [`round-1-data/cross.json`](round-1-data/cross.json). Here 'O6' is finding O6 of [field O](../abstraction.md) and 'P2' is finding P2 of [field P](../individual-differences.md). No skeptic attacked this crossing (see 'Limits' under [How this synthesis was made](#how-this-synthesis-was-made)).

### Where the two reports agree

1. **Present knowledge is the learner variable with the best evidence** for adjusting how much help a learner gets (O6; P1, P2; A7). The weight rests on one meta-analysis (Tetzlaff et al. 2025; 60 experiments, 5,924 learners): help raised learning for low prior knowledge (d about 0.5) and lowered it for high (d about -0.43), with very high heterogeneity. The harm to knowledgeable learners shrinks to about -0.2 when knowledge is measured within the sample; that figure is one piece of the reports' own arithmetic. Joint grade: medium on direction, low on size. Field P holds three contrary signs.
2. **Matching teaching to declared learning styles is not supported** and should not route the climb. Six distinct sources go against it and three isolated, unreplicated crossings go for it.
3. **No trait other than present knowledge has earned a routing rule**, and neither report claims that none exists. The tests are far too small: an interaction test needs more than 100 learners per condition.
4. **Separate routes by 'prover type' are not supported.** Habits are observed in about six small observational studies (n at most 18), and no study tested a typology as a teaching rule. Both reports prefer teaching every learner the link between instance and general statement; the one controlled support is generic self-explanation training (Hodds et al. 2014, one group).
5. **A learner's declared preference may decide what is offered first**, as a choice under H19, but not the method or the steepness. Learners misjudge what helps them, and learner control has about zero average effect on knowledge.
6. **Whether the steepness should vary with knowledge is an analogy from help**, held at low confidence by both. Four direct tests are known, mixed, with pupils and non-mathematics undergraduates in single sessions; none crossed instance-first against statement-first order with measured knowledge.

### Where they conflict

| Conflict | Field O's side | Field P's side | Resolution or test |
|---|---|---|---|
| Is there a single default climb, or no evidenced default? | O1: neither examples-first nor general-first is supported (about 17 order studies, single sittings, mostly non-mathematics); the steepness probably differs between learners, by analogy only. | One default climb for every learner, help adjusted by present knowledge, all learners prompted to connect instance and statement; P does not claim any particular order is evidenced. | Mostly a difference of wording. One rule applies to all learners, but its content (cases or statement first) is not evidenced, so it is an authored hypothesis to test. Field G's G11: learned sequencing beat every baseline in none of 8 studies. Test: field O's follow-up 2 (randomise, with consent, which comes first, against a strong designed default). Low confidence. |
| Does adapting to knowledge beat one well-designed fixed sequence? (field A against field P) | O6 with A7: help should thin as knowledge thickens, which argues for a lesson computed per learner (proposal P5); A9 reports an adaptive win (effect size 0.46). | P2: against no adaptation the evidence is fairly consistent; against a designed fixed sequence there are three direct comparisons: one win (in less time), one tie, one match. A9's 'fixed' study is, on P's more specific reading, tailored against yoked. | Adaptation is supported against no adaptation, not yet against a strong fixed default. Since over-help costs little, the gain may be mostly time. Test: knowledge-keyed thinning of worked steps against the best fixed climb authors can write, delayed unaided outcome, hours recorded. |
| Could any trait other than knowledge set the order of examples? | Leads: Siler and Willows 2014 (not read) and the Hyperproof course comparisons (abstracts only). | P read the Hyperproof study in part (35 completers, intact classes, heavy dropout). New candidate: a rule-seeking against example-memorising orientation, crossed with blocked against interleaved examples (four sources, adults, artificial categories; the orientation can be flipped by a prompt). | P's reading governs. The orientation is the one live lead. Since it can be instructed, a design might set it rather than route on it (this synthesis's inference). Test: field P's follow-up 1 (orientation by order on proofs over weeks), with an arm that instructs rule-seeking. |
| Should prompts to cross between instance and statement be chosen by what a learner leans on? | O5 (O's inference): prompts could be keyed to an observed leaning (H20), not a declared type. | P7: pushing against a habit was never tested; generic self-explanation training for everyone. P6: habits are not stable across areas, so a leaning is read per area and recent window and no type is stored. Field G: no validated way to observe a leaning in written proofs. | Default to generic prompts for every learner; keep habit-keyed prompting as a prototype arm, after field G can measure a leaning. |
| Should proof experience set how many warrants an explanation states? | O asks P to test Inglis and Alcock's untested conjecture that explicit warrants help weaker readers and hinder stronger ones; O6's own rule is to err towards more help. | P11: treat proof experience as knowledge read from work. The nearest tests are mixed: one for a reversal, three against or null, all on text, not proof. | Full warrants by default; sparse warrants for experienced readers only after a test (field P's follow-up 2). |

### Design consequence

The worry that the climb may have no single answer is neither confirmed nor excluded: nothing studied the fixed audience, and the evidence is short, mostly non-mathematical and never on proofs. What the evidence supports today is **one rule for every learner, adapted on present knowledge alone**:

1. The content of the default (cases or statement first; how many examples) is not evidenced, so it is written as an authored hypothesis and tested. The best-supported shape for attached examples is a compared pair with a 'what is shared' prompt, principle after (small in mathematics, d 0.23).
2. Adapt only the amount of help: worked steps and stated warrants are generous by default and thinned on clear, delayed evidence from several items and occasions, never on self-report. This runs on authored rules plus the learner's own record, so it needs no pooled norms and does not touch the proposal P1 ruling. Adapting on a trait or rate would need population norms, which is an owner ruling.
3. Which example counts as 'concrete' may be chosen from what the learner already holds (untested inference).
4. No profile field for declared style, imagery, passion, health or a cognitive test. A 'leaning' may be recorded per area and recent window as an observation, not a routing key, once field G can measure it.
5. Teach every learner the link between instance and statement: generic self-explanation training and prompts to cross both ways.
6. Declared taste may choose what is offered first, under H19, not the method.

Field P's open caution is that defaults suited to the weaker learner may fit a self-selected, high-aptitude audience badly. Follow-up 8 takes this up.

### Prototype tests

1. **Order by measured knowledge:** randomise within each learner, unit by unit, whether a compared pair of instances or the general statement comes first. Compare with a strong authored default, and use a delayed unaided outcome. Early numbers can settle the default, not the interaction, which needs more than 100 learners per cell; a within-learner crossover over many units gains power (this synthesis's inference).
2. **Orientation by order:** observed orientation crossed with instance-first or statement-first and blocked or interleaved examples on proofs over weeks, with an arm that instructs rule-seeking.
3. **Knowledge-keyed adaptation against a strong fixed climb**, outcome delayed unaided performance plus hours spent (settles A7 against P2).
4. **Warrant density:** the same proof with full and sparse warrants, read by learners whose records differ.
5. **Generic against habit-keyed prompts**, after self-explanation training; needs a validated leaning measure first.
6. **Compared pair against single example against bare definition** at proof level (field O's follow-up 1).

### Hypotheses touched

- **H14:** consistent; no ordering gate and no trait route are supported. Low.
- **H16:** computed curricula only from present knowledge; 'computed' must earn its place against a strong default. Low.
- **H17:** help thins as knowledge thickens (direction supported); thickening a special case in forms that do not generalise may hinder the extension (theory and small observations). Low.
- **H19:** sharpened; taste may choose what is offered, not the method or steepness; prompted comparison beats leaving it to chance. Medium for groups, low for one person.
- **H20:** noticing a leaning is consistent but untested as a habit-keyed rule; it has no validated instrument in written proofs. Low.
- **H22:** present knowledge is the variable with the best evidence; against adding declared styles; traits not supported as routing keys.
- **H23:** the engine's climb rules read knowledge, not traits, and are authored hypotheses tested against strong baselines. Low.
- **H15:** what is within reach depends on present knowledge read from work; proof experience is knowledge, not a gate or trait (inference).
- **Proposal P5:** supported in direction against no adaptation, low against a good fixed lesson; attached examples best as a compared pair.
- **Proposal P1:** knowledge-keyed adaptation by authored rules does not need normed parameters; trait- or rate-keyed adaptation would.

## Follow-up questions issued

Ten follow-up questions pass the inclusion test (an answer could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted). Each is aimed at one field, uses the findings of others, and will be recorded on that field's ticket. Here a design-question report (judging proofs #12, exercises #13, teacher and peers #33) counts as a field: each follow-up still targets exactly one report and is recorded on that report's ticket. They are listed in the resolver's rank order. 'Working hypotheses' are what the selector expects the session to find, so that a surprise is visible; they are not H1 to H27.

### 1. Field K: what each content state may claim

**Target:** [engineering](../engineering.md), ticket #24. **Arm of the inclusion test:** how the library is made and trusted. **Runs:** before 7 December.

**Question.** Reconcile the provisional ruling in engineering.md section 3 (what each content state may claim) with the reports merged after K's base: philosophy-of-practice (D), ai-in-learning (H) and judging-proofs (#12), and with formal-knowledge (E) and formal-to-informal (M) where they bear on it. For each state, say what it may claim, what it must say it did not check, and on what evidence. Say whether machine checks come before human review. Say whether the standard of the check that admits a proof may depend on its recorded provenance (H8). Mark each clause as evidence or as K's own inference. Say in advance that the provenance clause will come back as K's inference: reading yields only one curated library's written policy (pi-Base, K14, testimony) and D16's 'an AI author has no track record', which is D's own inference in its 'Means' line. That clause therefore needs the owner ruling named in H8's settle_by. Add one clause: for each state, list the human or measured checks it requires, so that the synthesis can set them against the review budget (Q100). Do not estimate the budget.

**Uses findings of other fields:** D: D5, D16, D17, D18; H: AI17, AI24, AI25, AI26, AI27; JP F6, JP F10, JP F11; E: E4, E18, E19; M: M2, M3; F: LS8; J: J10; B: B8.

**Hypotheses it bears on:** H8, H10, proposal P4; the list of checks per state is set against the review budget (Q100).

**Working hypotheses:**

- 'Reviewed by a human' must name the reader, the background assumed, the written standard and how far the reading went. D16 rests on three independent observational sources on research mathematicians: Greiffenhagen 2024 (interviews with editors), Geist 2010 (13 editors) and Mejía-Ramos and Weber 2014 (self-report survey). Löwe 2022 adds a model (testimony). On contested proofs there is one judgement-task study, Inglis 2013, cited by B, #12, D, K and scouting, counted once and read in part only by B. Its counterweight, Weber and Czocher 2019, is known second-hand. None of these studied the fixed audience.
- Whether a machine-written unit needs wider review than a human-written one cannot be settled by reading. The only support is D16's inference and pi-Base's written policy (K14). Provenance is recorded either way.
- Readers over-read state words, and explaining a label helps. Four sources bear on labels. Carreira 2025 is a formative usability study in which 3 of 10 password-manager users took a 'verified' icon to cover the whole product (read in part). Pennycook 2020 is read as an abstract only. Altay 2024 and Wingen 2022 are online controlled experiments with lay adults. In Wingen 2022 (read in part), the credibility gap was d = 0.14 to 0.18 with minimal information and 0.25 to 0.70 with an explanation of what 'peer-reviewed' means, measured in separate studies. So each state should list what it did not check. M's rating study (Ayers 2021: 11 Cambridge students and post-docs rating a proof in Lean syntax) is confounded by unfamiliar syntax and ceiling effects. It shows only that one study did not find over-trust; it does not reverse the direction. None of these sources is on mathematics learners or the fixed audience.
- Fidelity review errs, but its rate has been measured only on benchmarks. D5's case, where the audit flagged a true generalisation, is our own check of one statement [I]: it shows that review can err and gives no rate. The measured figures come from about four observational benchmark sources in E19: model judges at 77 to 86% accuracy on 859 items labelled by doctoral candidates; medallist checkers rejecting about 28% of model-passed statements; and BEq at 98 to 100% precision with 31 to 48% recall. They are preprints on competition and textbook statements, with no learners. So 'formal statement matches this sentence' must carry its check's measured error or say that the error is unmeasured.

**Why now.** Proposal P4 is 'against in part' (medium), H10 'against in part' (medium) and H8 'against in part' (medium), with the check standard left open. K's ruling (engineering.md lines 312 to 329) says it is provisional until D, H and #12 report. All three have merged, so this is real revision, not housekeeping. All inputs are merged reports, so the session can run unattended.

**Housekeeping bundled with it.** Give summary items 3, 5, 6, 12 and 13 a 'means for Archē' clause. Add H6 and H20 (from K3) to the 'against' line and H19 to item 11. Revisit the Q158 and Q148 rows. Flag Richardson 1968 (from memory), Berzak 2016 and Koyama 2020 (abstract only), and Erol 2025. For Inglis 2013, carry B's reading (in part), not K's snippet. Source or drop the Q126 range '2.5–16%', the word-to-token conversion, and 'pinning and bisecting is established practice'. Note that Anthony 2005 also studied graduate students, and that K2 drew no objection.

### 2. Judging proofs: measured error rates, base rates and what a profile entry is worth

**Target:** [judging proofs](../judging-proofs.md), ticket #12. **Arm of the inclusion test:** how understanding is measured. **Runs:** before 7 December.

**Question.** For each route in judging-proofs section 4, collect the measured false-pass and false-fail figures that exist and say on what kind of proof and population each was measured. The routes are: A, no judge of free prose, including the learner comparing an attempt with prepared criteria; B, formal or controlled-language entry; C, a model as error-finder; D, prose translated into Lean; and E, a measured judge. The sources include QEDBench (Gonzalez et al. 2026), the Open Proof Corpus, Hard2Verify, Mahinpei's 30 scripts and the LeanSide classroom trial (F11). Search for reported base rates of flawed submissions among undergraduates' proofs in proof courses. Write the formula that links a judge's two rates and a base rate to the chance that a profile entry is false, with worked cases, and leave the acceptable risk to the owner. Say what the profile and the learner should see when a route falls short of a bar the owner sets: a flag, an 'unjudged' state or an attempt record. Say what recourse a contested rejection needs. Rider, revising F9: search the literature on coding solution and proof strategies (coding schemes in mathematics education; contest-solution classifiers) for measured agreement on technique labels. Say whether it changes H20's clause on recognising techniques in learners' proofs, or whether recognition stays unmeasured on proofs. Do not set the threshold. That choice belongs to the owner, like the standard of rigour in H20's settle_by.

**Uses findings of other fields:** G: G1, G2, G3, G12, G13; A: A3, A5; EX F1, EX F11, EX F12; H: AI19, AI20, AI21; I: I5; R F4; B: B4, B5; K: K5, K11.

**Hypotheses it bears on:** H20, H22, proposal P3; the rider bears on H3 and H20's technique clause.

**Working hypotheses:**

- Only Routes B and D have measured rates on learners' proofs, and Route D's come from one course. LeanSide had 137 submissions from 23 people in supervised sessions, so the submissions are not independent. It passed no submission with a wrong step and 2 of 24 incomplete ones, and it failed 27% of correct ones. No stand-alone model judge has a measured false-pass rate on learners' proofs (F1). On flawed university proofs, frontier judges passed 38 to 46% (QEDBench = Gonzalez et al. 2026, cited under several keys and counted once; observation, model-written proofs).
- The base rate of flawed submissions has not been measured for learners. Measured base rates exist only for model-written proofs on curated problems: QEDBench about 32% pooled, the Open Proof Corpus chosen to be about 50%, and Hard2Verify about 79%. The arithmetic in Route E and K5 is our own inference: at an assumed 5%, about 2% of passed proofs are flawed; at a third, about 1 in 6. Even with a reliable judge, one judged proof is one item. G2 finds that variance across tasks and occasions dominates, so a judged proof supports only a dated record of one task.
- The learner-as-judge route over-credits. G13 rests on one research group with two papers, on university students outside mathematics (Froese and Roelle 2022, N = 131; Froese 2024, N = 139 and 170). B4 is one conference paper. This route can record an attempt but cannot move 'produced'.
- Errors cost the learner in both directions. Li 2023 (read in part from the full text; quasi-experimental; paid volunteers from an introductory programming course for non-majors answering short code-explanation questions; not proofs) found that false passes harmed learning, largely because students did not notice them. Wrong rejections also harmed learning for students working alone and often led them to conclude that their correct answers were wrong. So recourse is needed for contested rejections, not only a guard against false passes. I5 (Kluger and DeNisi 1996) supports only a separate point: feedback of any kind is not shown to improve performance on complex tasks.
- Technique recognition: agreement on proof steps so far is 0.24 to 0.52, and none has been measured on proof techniques. StrategyDiversity reached a kappa of about 0.8 on contest answers. A strategy-coding search may find reliabilities for solution strategies, but probably none for proofs. None of these sources studied the fixed audience.

**Why now.** H22 is 'against in part' for stated confidence on prose proofs judged by a machine or by the learner, and its settle_by names #12 for judges' error rates and base rates. H20 is 'against in part' on free prose, and its settle_by names the research on recognising techniques. Proposal P3 is 'unsettled' until the owner rules on H20 against P3, and that ruling needs the measured figures and the formula. Route E already sets out the interval arithmetic. What is new here is the collected figures for each route, the base-rate search, the formula for profile entries and the technique-agreement search.

**Housekeeping bundled with it.** Trim the summary, which is at the one-page limit. Do not add a fetch flag for Li 2023: section 8.2 records it as read in part from the full text, with no fetch needed. Keep the fetch flag on Lawrence 2023.

### 3. Design question R: the jobs of a teacher or partner, revised

**Target:** [teacher and peers](../teacher-and-peers.md), ticket #33. **Arm of the inclusion test:** how it is practised; how understanding is measured. **Runs:** before 7 December.

**Question.** Revise the list of jobs a teacher or partner does, as ticket #33 asks, from the reports of A, B, C, G, H, I and J. For each job, say whether the library and checker already do it, which stand-in has evidence (of what kind, with whom and over how long), and which jobs have no tested stand-in. For each job with no stand-in, say whether filling it would need a person, a live model (in conflict with proposal P3) or nothing yet known. Distinguish 'no study found' from 'shown not to work'. Rider: weigh the evidence for solitude as fully as the evidence for company. Include the tested social stand-ins that failed or helped briefly, the split by motivation, and a search of mathematicians' memoirs and accounts of learning alone. Section 9 names that search as the largest gap on the solitude side.

**Uses findings of other fields:** A: section 4.8, A8, A12; B: B3, B5, B16; C: C8, C19, C20, C21; G: G16, G18; H: AI5, AI8, AI10; I: I13, I14; J: J11; N: N8, N9.

**Hypotheses it bears on:** H19, H20, H22, H24, proposals P2 and P3.

**Working hypotheses:**

- No study was found of a stand-in for the follow-up question that depends on the learner's last answer. The searches in A 4.8, B16, G16 and J11 found nothing, and B16's point is an inference from one study with four graders (Moore 2016). C19 and C21 place the substance of the Moscow sheets in this question (testimony). That a profile drawn from written work alone claims too much is our inference.
- Generic self-explanation training is the strongest stand-in for making the learner say the argument, but it rests on one group's studies. Hodds 2014 (d = 0.95 in the lab, about 0.4 in lectures; undergraduates) is cited by A, B, O, P, R and the case study and is counted once. R carries it as 'one group, replication unknown', and cites B's rider only if that has already reported.
- AI has been shown to take over only the help that can be prepared from stored solutions (H section 3). The one comparison of prepared and live help (Eedi 2025) had a person approving the AI's messages. So pacing, encouragement and a listener who asks back remain unshown.
- C reports jobs with no stand-in found: setting rigour and enforcing debts, regulating load and morale, keeping excitement alive, and acting as an unfamiliar examiner. I14 finds a person present in every tradition read, but whether the person causes persistence is untested beyond weeks.
- Rider, solitude. Some strong mathematicians learned largely alone, at a cost (C8, testimony). The tested stand-ins for company are weak. Matching strangers failed at the meeting step: 27 of 473 pairs met, and the self-selected pairs who met gained about 10% the next week (Zhang, Allon and Van Mieghem 2017, cited by R and I14 and counted once). Accountability partners went with less study (abstract only). Where results were split by motivation, study trios helped the less motivated and cost the more motivated time (Zhou 2023, one randomised study, plus practitioners' testimony; R F12). For a committed audience, this weakens the case for building company in early (low confidence). Nothing studied the fixed audience.

**Why now.** H24 and proposal P3 are 'unsettled'. H19 is 'against in part', and H20 and H22 are 'against in part' on clauses that turn on what a person does. The three decisions in ticket #33 wait on this list: a listener for H20, written work alone for H22 and proposal P2, and a human role for H24. R's base read only the scouting report and the case study, so this is a real revision.

**Housekeeping bundled with it.** Reword 'nothing has been tested over years' (lines 18, 69, 154 and 264) to match line 281. Give keys to the claims at lines 78, 106 and 160. Flag Ma 2018, add a row for Charness 2005 and check Golde 2005's population. Paraphrase the A3-13 quotation, which comes from a paper that asks not to be quoted. Use Alcock 2016 (read in full), and weigh Mullen 1991 among the costs of groups. In the summary, replace 'decision 1' and 'decision 3' with H20 and H24. Mark the P2 row as bearing through B16 by inference only.

### 4. Field E: libraries whose checked text is readable prose, and Mathlib's coverage at Archē's level

**Target:** [formal knowledge](../formal-knowledge.md), ticket #18. **Arm of the inclusion test:** how the library is made and trusted. **Runs:** before 7 December.

**Question.** Treat libraries whose checked text is itself readable prose as a library format, not a learner tool (E's own follow-up 5). The systems are Naproche/ForTheL, Lurch, Verbose Lean, Diproche and Waterproof. What has been formalised in each beyond the introduction to proof? At what authoring cost? What exactly does a pass certify about the prose a reader sees? Rider, from judging-proofs: run a sampling check of how far Mathlib's coverage allows prepared exercises at Archē's level in topology, analysis and algebra. Try to state a small sample of exercises per area at the pinned Mathlib commit, and record which ones fail and why. Learner entry is out of scope here; it belongs to K11 and #12 Route B.

**Uses findings of other fields:** K: K11, K1; JP F10, JP F11; M: M2, M3, M10; H: AI23, AI24; EX F9; J: J12; F: LS6.

**Hypotheses it bears on:** H10, H20, proposals P4 and P8.

**Working hypotheses:**

- If the checked text is the text the reader reads, the fidelity gap of Q99 narrows to the language's semantics but does not vanish. Under a green check, students still missed misreadings (M3), and a rule-checker flags some attempts a human would accept (AI23).
- Beyond the introduction to proof, the evidence will probably be demonstrations and authors' testimony, not measured authoring costs. The learner evidence now in hand is all at the introductory level and observational: Carl 2022 (Diproche, 127 respondents) and Otte 2026 (Waterproof, 34 consenting), plus one teacher-developer's testimony (Massot 2024).
- Mathlib's coverage at Archē's level is unmeasured. A sample is likely to show that many exercises need definitions or lemmas that are missing or stated differently. Those failures would bound H10's 'checked against Lean where possible', Route B of H20 and P8, and their extent is unknown. Nothing here concerns the fixed audience.

**Why now.** H10 and proposal P4 are 'against in part' (medium) on the gap between prose and formal statement. H20 is 'against in part' because free prose cannot be checked today. Proposal P8 is 'sharpened' (medium) and depends on what can be stated in Lean. A prose-readable checked format, and a measured coverage at Archē's level, bear on all four without live AI. E's own follow-up 5 and M's question to E name these systems as unread.

**Housekeeping bundled with it.** Complete section 5's findings column: H11 row (E7, E11, E12, E15, E17), P9 (E8, E9) and H10 (E2, E4, E7, E14, E16, E19). Put 'against' for proposal P4 in summary item 1 and hypotheses in item 8. Reconsider Q24 as 'in part' (E6). Name Hipster in E11. Fix the 'used in' cells and the malformed URLs. Add rows for Quaresma and Graziani 2026 and for Fuller et al. 2014. Source or drop 'over 2,600 pull requests'. Label Peeters 2009 as second-hand. Mark section 3's ALEKS figures as taken from field G.

### 5. Field B: how proof knowledge is kept or lost, and a replication check

**Target:** [proof-based mathematics at university](../proof-learning.md), ticket #15. **Arm of the inclusion test:** how it is practised; how understanding is measured. **Runs:** after 7 December.

**Question.** What is known about how knowledge of proofs and proof techniques is kept or lost over months and years? Which form of review protects it: repeating the same item, a new variant, rebuilding the proof from its idea, or later use in other proofs? Search the proof-education literature for delayed post-tests, and report the searches run if none is found. Rider: has the generic self-explanation training for reading proofs (B3) been repeated by a group other than its authors? First try to obtain the three candidates known by title: a 2016 Helsinki study, chapter 9 of a 2025 Springer volume, and Samkoff and Weber 2015. Then search by citation for any other study of self-explanation training on proofs that the Loughborough group did not run. If neither works, keep the flag.

**Uses findings of other fields:** A: A1, A2, A4, A17; P: P4; G: G8, G10; F: LS2; C: C4; EX F14; I: I12; R F2.

**Hypotheses it bears on:** H23; the rider bears on H5's default and on R's strongest stand-in.

**Working hypotheses:**

- No controlled study of proof skill runs past about three weeks (B17), and A found nothing on memory for proofs (A17). A targeted search that again finds no delayed post-tests would confirm that no forgetting curve exists for proof knowledge. H23's first job would then have to be defined and measured by Archē itself, for example as failure on a delayed, uncued variant. The search leaves forgetting unmeasured; it cannot show un-learning to be undefined.
- The only proof-adjacent evidence on loss in B is testimony from programme designers that knowledge is lost after an examination closes it (Bosch 2021, one source, B15). It is not a decay rate.
- The form of review is open. A2's finding that identical and isomorphic re-testing were no better than restudy comes from one experiment in VanGog and Kester 2015, on pre-service teachers learning number theory, not proofs. Preferring variants rests on the reports' inference (#13 F14).
- Protection by later use is weak for proofs, because proof work often does not practise its prerequisites (LS2; G10, makers' associations only). Rebuilding from the idea rests on one hedged witness, and another contradicts it (C4).
- Rider: B3 rests on one group (Hodds 2014; d = 0.95 in the lab and about 0.4 in lectures; undergraduates; cited by A, B, O, P, R and the case study and counted once). Finding P7 of field P adds that generic reading training worked. Nothing studied the fixed audience.

**Why now.** H23 is 'sharpened' at low confidence, and its settle_by names this research. Finding P4 of field P and G8 say that no forgetting model covers proofs. H5's default and R's strongest stand-in rest on the one group the rider checks. H23's settle_by named field A, but A already carries Q, and A itself asked B for proof-retention studies.

**Housekeeping bundled with it.** Give summary items 1, 2 and 9 a meaning for Archē, and add B6, B9, B12, B14 and B16 to the summary. For B4's 'about 0.18', name the source (the metacomprehension meta-analysis, Yang et al. 2023, read in full by G) instead of the scouting report. Add 'named from memory' rows for Rohrer on interleaving, Chi, Feltovich and Glaser 1981, and Cheng et al. 1986. Source 'rapid flitting' and the Q56 row. Change the Q127 row from 'does not bear' to 'not searched'. Add the missing kind and population tags. Give B16's Moore-method description a source key. Name B15's testimony in the H23 row of section 5.

### 6. Field A: free order, computed or authored lessons, and the unit a learner studies

**Target:** [learning and memory](../learning-and-memory.md), ticket #14. **Arm of the inclusion test:** in what units; how it is practised. **Runs:** after 7 December, ideally after the owner's fetches 1 and 2.

**Question.** Issue the scouting report's question Q (scouting.md section 2, 'Considered and not added: Q'), and answer its parts in this order. (1) How free should the order of study be (H14), and should the lesson be computed or authored (P5)? (2) Does the library need connecting text or long-form routes beside its units? (3) Should the small unit the library stores (H4) also be the unit a learner studies? Part 3 is last because its settle_by goes to a prototype. Revise A's answers in 4.1 and 4.3 using the findings of B, J and O, which A did not have when it wrote them, and those of C and F where they bear. Rider (Q44's research part): when two proofs of one theorem are compared, does comparison at first meeting beat comparison after one proof is known? Rittle-Johnson and colleagues 2009 and 2012 are known only from the authors' later account. Run after the owner has tried to fetch the learner-control and connecting-text studies (items 1 and 2 of the fetch list ([Sources for the owner to fetch](#sources-for-the-owner-to-fetch))). If they cannot be had, run anyway and keep the flags, and say that the answers then rest mostly on abstracts.

**Uses findings of other fields:** B: B1, B2, B3; J: J1, J2, J3, J5; O: O1, O2, O7; C: C21; M: M6, M7; F: LS4, LS9; I: I6; K: K13; R F11; CS F11.

**Hypotheses it bears on:** H14, H4, H5 (Q44), proposal P5.

**Working hypotheses:**

- Free order is harmless on average and not shown to help. I6 (Patall 2008, a meta-analysis, plus the Karich 2014 abstract) finds choice not shown to improve learning (d = 0.10, not significant) and is silent on harm. So a computed default is needed. The evidence leaves open a lock that only withholds a recommendation (A6, LS4, I6). Learners alone use choice and help badly (R F11), and M6 and M7 bear here. The one test of order in a craft found no difference (Daniels 2022, via J), and no ordering of examples is evidenced (O1).
- The stored unit can stay small while the studied unit is a computed sequence (A 4.1). But proofs should be shown as plain linear text, the only layout that no tested rival beat (B1). On commentary, the evidence is narrow. One small randomised study found worse two-week retention after narrated, animated commentary on one proof (49 real-analysis students). A second found lower reading effort, but no loss of comprehension, when such commentary was available but switched off (34 students). Both are one group (Roy 2017, cited by B2 and D15 and counted once). Connecting text kept as written text is untested in proofs.
- The case study found that pieces written apart did not compose into one lesson, and that its rule for computing the lesson could not be completed (case study F11; our own inference from one designed lesson; no learners). That points to authored long-form routes. Examples are the Moscow sheets, whose authored order is itself the hint (C21), and the crafts' drafted cores (J2). None of these has outcome data. A compared pair with a prompt is the best-supported shape for attached examples (O2, small in mathematics).
- Rider: comparison at first meeting beat comparison a day later at a slower pace (partly second-hand). It is untested on proofs. Nothing studied the fixed audience.

**Why now.** H14 is 'sharpened' at low confidence. Proposal P5 is 'against in part' (low) on 'attached to units' and on the computed lesson. H4's display question is open, and Q44 blocks the first lesson of every theorem with several proofs. The scouting report recorded Q for this synthesis to issue once A, B, J and O had reported, and all four have. It ranks below B because, until the fetches land, it would mostly reread the same abstracts.

**Housekeeping bundled with it.** Add a summary item for A9, or say why it is left out, and record what the attack tried against it. Give A18 its hypothesis numbers. Take up the second clause of Q108 in its row. Add a row and tag for Beagley and Capaldi (via Lyle). Re-flag Hopkins 2016, Lyle 2020 and Kaminski 2008 as second-hand. Add fetch flags for Nelson and Dunlosky 1991, Soderstrom and Bjork 2015, Custers and ten Cate 2011, and Pawl 2012. Reword the Sala and Gobet 2017 figures (music and working memory). Add the grades 2 to 5 subgroup to A10's population. Do not cite M for H4: M's findings are silent on it.

### 7. Field I: what kept the adults who persisted

**Target:** [motivation](../motivation.md), ticket #22. **Arm of the inclusion test:** how it is practised. **Runs:** after 7 December.

**Question.** Adults who study alone or part-time mostly stop (LS3, LS11). What kept the minority who persisted, in Open University, open-online-course and personalised-system-of-instruction (PSI) data, and in any study of adults learning proof-based mathematics on their own? Run searches that no report has run: proof study in distance and open education, including part-time pure mathematics at the Open University (M208); self-taught adults in advanced mathematics; and accounts of people who persisted for years without grades. List each search and its result. A result of 'none found, searches listed' is valid and should be reported as such. Keep separate what selection explains (who enrols) from what the platform could sustain.

**Uses findings of other fields:** F: LS3, LS11; N: N9; R F12, R F13; B: B17; C: C8; A: A4.

**Hypotheses it bears on:** H13, H19, H24, and the claim that nothing studied the fixed audience.

**Working hypotheses:**

- Persistence data will be observational and about other populations: distance students, online-course learners and PSI cohorts. None of it will show what causes persistence.
- Many of the few who persisted had a person in their study, such as a tutor, a study partner or a correspondent (I14, N9). Whether that person caused persistence is untested beyond weeks.
- B17 already ran a dozen searches for self-directed adults learning proof-based mathematics and found none, including 'Open University pure mathematics distance learning students proof'. The new searches may also find none. The Open University's own retention reports were blocked and are on the fetch list ([Sources for the owner to fetch](#sources-for-the-owner-to-fetch)). If they still find none, the fixed-audience null is exhaustive for these routes and not only for the ones run so far.
- Whether the audience's persistence is given by selection or must be sustained by Archē cannot be settled by reading. It needs a followed cohort.

**Why now.** H13 and H24 are 'unsettled', and H13's verdict sends the persistence data to field I. H19 is 'against in part'. Two follow-ups addressed to I, from learning-systems and teacher-and-peers, are otherwise unaccounted. Scouting and teacher-and-peers record distance education and self-taught adults as not searched. Without this follow-up, the statement that 'nothing studied the fixed audience' would overstate the null.

**Housekeeping bundled with it.** None is recorded for I. Use Zhang, Allon and Van Mieghem 2017 at its read status. It is cited by I14 and R and counted once.

### 8. Field P: defaults for a strong, self-selected audience

**Target:** [individual differences](../individual-differences.md), ticket #28. **Arm of the inclusion test:** how it is practised; what is taught. **Runs:** after 7 December.

**Question.** Do defaults chosen because they suit the weaker or newer learner fit a self-selected, probably high-aptitude audience badly, and when should a default change as knowledge grows? The defaults are generous help, worked steps, full warrants, teaching before attempting, and guidance offered unasked. Separate what aptitude predicts from what present knowledge predicts. Read what no report has used. (1) The spread of aptitude in a self-selected audience: Park, Lubinski and Benbow 2013 was read in part and not used. (2) The prior-knowledge and adult-subgroup moderators in Sinha and Kapur 2021 and in Alfieri, Brooks, Aldrich and Tenenbaum 2011 on discovery-based instruction. Both are reachable: A read them, in full and in part respectively. (3) A search for any attempt-first study at the level of proofs. (4) Accounts of when a worked-step or guidance default should fade as knowledge grows. If the readings in (2) to (4) add nothing beyond P, O, A and #13's findings, say so in one paragraph and stop.

**Uses findings of other fields:** A: A7, A10, section 4.6; O: O6; EX F16; R F10, R F12; I: I8; B: B3.

**Hypotheses it bears on:** H18, H16, H23.

**Working hypotheses:**

- The reversal is carried by present knowledge, not aptitude. In one meta-analysis of 60 experiments, help raised learning for learners with low prior knowledge and lowered it for those with high (Tetzlaff 2025; read by O, used by A, cited by P through them; counted once). Aptitude alone has no replicated crossover (P1; Kowollik 2009), and Whitener 1989 points the other way.
- High aptitude therefore does not remove the case for generous defaults when an adult is new to an area. The cost of over-help (about -0.2 when knowledge is measured within the sample, by O's and A's own arithmetic) falls mostly on time.
- Attempting before teaching reversed for students with more prior knowledge in one randomised study (He 2025; 505 science undergraduates; small effects; near transfer; #13 F16). Every study in A 4.6 imposed the order, and none was on proofs. Guidance an advanced learner does not need added nothing or hurt (R F10). So the defaults for attempting and for help should move with the measured knowledge of the area.
- I8 says, from abstracts only (Hidi and Renninger 2006 is on the fetch list), that supports suited to beginners may hinder a well-developed interest. This session cannot settle that. Nothing studied the fixed audience. Most reports searched for it without result, but distance education and self-taught adults were not searched (I's follow-up).

**Why now.** H18 is 'sharpened' (low), and its settle_by puts research first: the meta-analyses' moderators and a proof-level search. H16 and H23 adapt on knowledge only. The O x P crossing left open the question of 'defaults suited to the weaker learner' (P's follow-up 8, not examined).

**Housekeeping bundled with it.** Give summary items 10 and 11 a meaning for Archē, and trim the summary. Add a sentence that no hypothesis as written is contradicted; the only 'against' is on declared learning styles. Add fetch flags for Little, Nepangue and Longares 2025, Belanger 2013, Kollar 2014, McNamara 1996, O'Reilly 2007, Goldwater 2018, EJ1248039, Kalyuga and Sweller 2004, and Mageau 2009. Add rows for Schoenfeld 1985 and for Massa and Mayer. Name the later account behind the Burton figures. Qualify finding P2 with its threshold (p < 0.1). Fill the missing populations, and drop or mark the uncited rows.

### 9. Exercises: items for illumination, unprompted connection and technique choice

**Target:** [exercises](../exercises.md), ticket #13. **Arm of the inclusion test:** how understanding is measured; how it is practised. **Runs:** after 7 December, using judging proofs' rider if it has reported.

**Question.** What item forms could give evidence that a learner sees what a piece of mathematics illuminates, sees a connection unprompted, and chooses a technique unprompted, at the level of proofs? Which of them can be marked by rule, and which need a judge? Start from the case study's attempts (F6), from D's account of illumination as a relation distinct from explanation, and from the facets in the one named model of proof comprehension (B6). State at the outset that, without the owner's ruling on what 'illuminates' means (H1's settle_by), the answer can only be candidate forms. Tag each form as rule-markable or judge-needed and give its evidence. Validity is left to a prototype. If #12's rider on technique agreement has reported, use it for the technique-choice item.

**Uses findings of other fields:** D: D7, D8, D11, D12; A: A12; O: O2, O8, O9; G: G15, G17; C: C2; J: J4; B: B6; JP F9.

**Hypotheses it bears on:** H1, H2, H3.

**Working hypotheses:**

- The one tested item form is an item that does not name the connection, scored before and after a hint (A12). It is one strand of controlled studies outside proofs. Adapted to proofs, it could test unprompted connection, with a judge needed only for the free answer.
- That 'illuminates' splits into checkable parts and a judged remainder is the synthesis's inference. The candidate parts are which step of a later proof a result does (D12) and the near neighbours mathematicians generate by asking standard questions (C2, testimony). D12 itself says that illumination may be symmetric and that nothing makes it checkable on its own (testimony and philosophical argument). The case study found no item of any kind for it (F6).
- B6's facets, 'transfer of its method' and 'illustration with examples', are the nearest existing templates. Their evidence is testimony from 9 mathematicians plus one observational study of 64 students, in which the local and holistic facets did not separate. The validated tests (Mejía-Ramos 2017) are withheld.
- Unprompted choice of technique can be measured only if the item does not name the technique before the attempt (J4). Even then, an attempt shows the choice, not the grasp, and direct link measures reach only association (G15). Marking the choice needs technique recognition, which has not been measured on proofs (#12 F9). Nothing studied the fixed audience.

**Why now.** H1's sharpened wording says 'illuminates' has no tested measure, and its settle_by asks for an operational meaning and a test of whether rule-checked items reach the three legs. H2 is 'unsettled'. H3 is 'against in part' on naming techniques before the attempt. This does not duplicate rank 2: rank 2 concerns judging whole proofs, and this concerns items for single facets.

**Housekeeping bundled with it.** Add case-study rows for Q117, Q159, Q27, Q52 and Q88, and reconsider Q72 and Q73. Reconcile Ericson 2018's read label. Mark the Edwards and Ward 2004 and Schoenfeld 1979 quotations as not located verbatim. Add populations for Frisbie 1971, Sinha and Kapur 2021, Evans and Dietrich 2022, and PD2004. Update synthesis-20, synthesis-21 and findings-1-06, and the line 'often in less time'. Soften the figure of '100 learners per item', which is the author's testimony. Add H numbers to summary items 3, 5 and 10.

### 10. Field J: checker policies and transfer to paper proofs

**Target:** [neighbouring crafts](../neighbouring-crafts.md), ticket #23. **Arm of the inclusion test:** how it is practised; how understanding is measured. **Runs:** after 7 December.

**Question.** Search for controlled or delayed-unaided studies of proof-checker policies: withdrawing the running display of goals as a learner advances, or checking only after a finished attempt. In these studies, unaided proof skill on paper should be measured weeks later. Also look for any study of how learners without grades at stake use a free or rationed checker. Revise J12 with what is found, and say whether the checked-entry route H20 keeps trains skill that reaches paper proofs.

**Uses findings of other fields:** JP F10, JP F12; EX F9; K: K11; B: B17.

**Hypotheses it bears on:** H20, H19, proposal P8.

**Working hypotheses:**

- None will be found that is controlled and runs for weeks. J12's evidence is one course with weak transfer to paper and gains of unknown size on paper. The staged withdrawal (Bohne and Kreitz 2018, read in part) was one small attempt without controls and gave mixed results.
- #12 F10 reports that where checked entry let learners click through, their paper proofs suffered. Every study of checker limits had a grade at stake (#12 F12), and the ungraded audience lacks that pressure. So results with grades may not carry over to it.
- If transfer stays unknown, the profile should include proofs written without the checker. This is J's own inference. Nothing studied the fixed audience.

**Why now.** H20 is 'against in part' (medium) and keeps formal or controlled entry as its one reliable route. If that route trains a skill that does not reach paper proofs, it serves the aim less than the verdict suggests. The question also bears on H19 and P8. J proposed the search to B or K, and judging-proofs asked I and P about ungraded checker use. Neither request was issued until now.

**Housekeeping bundled with it.** None is recorded for J.

### When they run

Only about four follow-ups can run before 7 December 2026. Ranks 1 to 4 run before that date: field K (content states), judging proofs (error rates, base rates and the formula), design question R (the teacher's jobs) and field E (prose-readable checked libraries and Mathlib's coverage). Ranks 5 to 10 run after it: field B (retention of proof knowledge), field A (order, lessons and units; best after the owner's fetches 1 and 2 below), field I (persistence), field P (defaults for a strong audience), exercises (items for illumination and unprompted choice; it uses judging proofs' rider if that has reported) and field J (checker policies and transfer to paper). All ten can run unattended.

### Proposed and not issued

The selector's first list had eight follow-ups; the resolver issued ten and set aside the proposals below, each with its reason (first two sentences shown, or the whole reason where it is short; full text in [`round-1-data/resolved.json`](round-1-data/resolved.json)).

| Proposal | Why not issued |
|---|---|
| Field G follow-ups named in H22's settle_by (learners' accuracy in judging their own proofs; the reach of an entrance examination) and the blocking Q108 (an outside criterion for the profile) | Folded where they can move a verdict: the learner-as-judge route is part of #12's follow-up (rank 2). The reach of an entrance examination and the outside criterion are already named in H22's wording (delayed unaided work on fresh items; blind pooled expert judgement). |
| Seeded test sets of planted-flaw proofs and units to measure the miss rates of judges, reviewers and checks (H follow-up 1, K miss-rate audit, D seeded review, N adversarial challenge set, #12 measure-don't-search, engineering judging pilot), and a fresh agreement study of technique tags with expert labellers | These are prototype measurements. They need expert labellers and Archē's own units, which an unattended research session lacks. #12's rank-2 follow-up collects the existing figures and the formula, and its rider searches the literature on agreement in coding strategies. |
| Measuring reviewer minutes per kind of unit (ai-in-learning); what quality check replaces the volunteer editor (learning-systems to H and K); expert review cost per statement (formal-knowledge to K); whether a second agent's reading can carry review (Q164) | These are prototype measurements on Archē's own units. K's rank-1 follow-up lists which checks each state requires, and the synthesis sets that list against Q100 as a cross-cutting conflict (critic's items; see [What the critic found missing](#what-the-critic-found-missing)). |
| The learner-burden half of E's controlled-language question (controlled languages as the learner's entry form beyond the introduction to proof) | K11 and #12 Route B already carry the evidence, which is all at the introductory level and observational: Carl 2022, Otte 2026 and Massot 2024 (testimony). No study beyond that level is known to exist. |
| Other prototypes proposed by reports: O's order by learner, compared pair against bare definition, abstraction deepening the concrete, and conversion between forms; P's orientation x order and warrant density; A's delayed reconstruction and attempt-then-show; B's layout and impasse-ladder trials; I's profile display and return-after-absence tests; J and #13's naming-before-attempt test; M's fidelity measurement and per-step confirmation; H's label experiment; K's fidelity, step-alignment and upgrade pilots; measuring-understanding's smallest generalizability study on proof material (G2's open point) | Each is a prototype test, not reading. They go to the list of what only a prototype can settle in 'The fundamental approach'. |
| Proposed teardowns (Math Academy's proof courses for H16, the Moscow problem sheets, nLab and Kerodon, pi-Base, Groupprops, ALeA, Lichess, the Steps Method) and a case study of a long-lived study community | The vision statement reserves teardowns and further case studies for the second wave. H16's verdict already says there is no evidence either way on Math Academy's principles for proofs. |
| J follow-up on olympiad training: how named techniques are ordered against whole problems, and with what outcomes | It would add one more craft precedent of the kind C (Moscow sheets, Schoenfeld) and J already report. H3's open points (when to name a technique; which moves earn technique units) need a prototype and an owner ruling, not more testimony. |
| Agreement study of mathematicians judging proof sameness (H6, H9; D's follow-up) and D's philosophy of examples and techniques (Q155, Q157, Q161) | The agreement study would have to be commissioned or run as a prototype. The philosophy rows add argument only. |
| E's network-importance reruns (Gangloff's dependency height on the undergraduate list; Groupprops' importance rank; a rerun of E9 by topic) for H11 | H11 is 'sharpened' (medium), and its practical rule (a computed canon fitted to drafted lists; use counts weak for theorems) would stand whatever a rerun gives. E9's data were deleted, so a rerun would be a new computation, better done with the second wave's structures. |
| E's checks of whether Tau Ceti and the Isabelle AFP keep several proofs (proposal P8), of Stacks references against Mathlib dependencies (proposal P6), and of IsCompact.prod against the case study's lists | Proposals P8 and P6 are 'sharpened' (medium). These checks would refine where formal alternatives live and how 'uses' edges compare, which does not change the approach now. |
| H12: transition-to-proof reading on whether a logic layer or entrance check helps, and whether conditional reasoning develops through proof study (B's follow-up on Vinner and Dreyfus, Attridge and Inglis 2013, Cheng 1986); where the platform should start, and adults returning after years | B's session carries proof retention plus one rider. H12's open choice (taught, checked or left to develop) needs a prototype with the audience. |
| Exercise forms beyond the first proof course (exercises to B) | B17 and the round's searches found proof-learning evidence concentrated at the transition-to-proof level. B's session carries retention and the B3 rider. |
| K's accessibility search (blind mathematicians' accounts; Nemeth against UEB) and K's 'own words' pipeline (Q105) | Accessibility is deferred, but not because no verdict turns on it. Picture-only explanations could change H5 and H15, and with them which paths are computed (individual-differences). |
| The Math Academy 'non-interference' principle against prompted comparison for near-neighbour theorems (Q114), and the Kestin 2025 against Bastani 2025 tutor results | Reading cannot settle either. Non-interference rests on the maker's untested account (LS1, G10), and prompted comparison has controlled support (A12, O2). |
| Owner rulings raised as follow-ups: whether proposal P1 forbids computing normed learner parameters; whether system-chosen probes are ordinary work (Q78); what a lock does (Q38); unlock thresholds (Q37); the conflict between H20 and P3; stating the solitary-learner assumption as a hypothesis; whether a statement's formulations are one unit and by what sameness test (Q01); which moves earn technique units (Q18); the ruling part of Q44 (one proof or several in a first lesson); who writes (Q136); and checking a reviewer's command of the material (Q137) | These are owner rulings, not research questions. The follow-ups at ranks 1, 2, 3, 6 and 9 supply evidence for them, and Q44's research part is A's rider. |
| Settle_by research for P6 (per-type checking procedures, including whether learners' pass and fail patterns can test an edge) | It comes after the owner rulings on connection types and the sense of 'uses', and testing edges with learners' patterns needs learner data (a prototype). P6 is 'sharpened' (medium). |
| Settle_by research for P7 (using hours to judge the library, which no report examined) and fitting hours from logs | Fitting hours needs logs from use (a prototype). Math Academy's practice of using hours is first-hand only through the owner (field L; critic's items; see [What the critic found missing](#what-the-critic-found-missing)). |
| Settle_by research for H15 (checking a statement's intelligibility for proof-level definitions) | Its settle_by puts it after the owner rulings on the lock and the reach rule (Q37, Q38). |
| Settle_by research for H25 (K re-pricing with measured token counts on learner-like proofs, including Lean-backed judging) | K9 already says cost does not force P3, so a re-pricing is unlikely to move a verdict. K's session carries the content-state ruling. |
| Settle_by research for H21 (read Bisin and Hyndman's results tables) | Housekeeping for the motivation report's next revision. It refines one source and does not need a session of its own. |
| Settle_by research for H10 (review cost and calibrated raters for a written house standard; how blind learners write proofs) | Review cost is a prototype measurement (see the line above on measuring reviewer minutes per kind of unit). Rank 1 covers what a 'reviewed' state must name. |
| Abstraction's follow-up to B (university design research on abstract algebra and topology: Larsen's guided reinvention of groups; the permutation-groups-first debate) and artists-and-scholars' follow-up to B (how problem posing is observed or trained), for H7 and O1 | H7's settle_by names Zandieh and Rasmussen 2010 and Alcock and Simpson 2017 first, and both are on the fetch list (item 14). B's session carries retention plus a rider. |
| Motivation's follow-up to A (spacing and retention across gaps of weeks, so that review survives holidays; incubation) | For proofs it waits on B's retention follow-up (rank 5). For generic material A already reports spacing results. |
| Demographic differences (gender results in inquiry-oriented abstract algebra and IBL, C18 and C23) | P did not treat gender. Both results come from graded classroom settings, and whether demographic differences belong in wave 1 is an owner question (critic's items; see [What the critic found missing](#what-the-critic-found-missing)). |
| N's seminars and cognitive apprenticeship; C's Cambridge and Oxford supervision study and the Carnegie Initiative appendices; A's later-round topics (retrieval-induced forgetting, knowledge revision); mathematicians learning unfamiliar mathematics (learning-and-memory to B) | The yield is thin for the cost. R's rank-3 revision covers what a supervisor or teacher does, and its rider covers memoirs of learning alone. |
| Fetch requests phrased as follow-ups (H's Kumar 2025; #12's Lawrence 2023 and Weber and Czocher 2019; B's flagged sources; D's section 7.3 list; G's abstract-only leads; A's ticket-named readings) | An unattended session cannot read sources that were paywalled or blocked. The most consequential are on the fetch list ([Sources for the owner to fetch](#sources-for-the-owner-to-fetch)). |

### How the objections to the follow-ups were settled

A follow-up skeptic raised 21 objections to the selector's list (it recommended keeping 4 items as they were, rewording 15 and retargeting 2). The resolver accepted all 21. The completeness critic's 17 items were answered too: 11 accepted and 6 accepted in part; none was rejected outright. The full list is in `objection_answers` of [`round-1-data/resolved.json`](round-1-data/resolved.json). Those answers, and `critic.json`, number the follow-ups by the selector's first list (there A was 5, P 6, B 7 and exercises 8); the follow-ups are named by target here to avoid confusion.

The most important settlements:

- Two follow-ups were added from the critic's items: field I (rank 7: what kept adults who persisted, with searches of distance and open education and of self-taught adults) and field J (rank 10: checker policies and transfer to paper proofs). Two further requests, which the skeptic found named by verdicts but asked of nobody, became parts of existing follow-ups: technique recognition (H3, H20) became a rider to judging proofs, and H18's research step (prior-knowledge moderators and a proof-level search) was folded into field P's question.
- The skeptic found citation errors in the working hypotheses and they were corrected: Li 2023 was read in part from the full text and needs no fetch; Kluger and DeNisi 1996 bears on how much feedback helps, not on the cost of a wrong rejection; finding F5 of judging proofs concerns judges' self-knowledge, not base rates; and two separate studies in B2 had been merged.
- The question to field E was split: the library half stays with E; the learner-entry half was not issued, because the introductory-level evidence is already in K11 and judging proofs' Route B.
- The critic's strongest point was accepted in part: the round had not searched distance and open education or self-taught adults, so the null on the fixed audience is not exhaustive. Those searches were issued to field I (rank 7), and three sources nearest the audience were added to the fetch list.
- Field L, the review load, pooled data against proposal P1, accessibility, age and the fixed points could not be settled by an unattended follow-up; they went to the owner or to this synthesis ([What the critic found missing](#what-the-critic-found-missing)).
- Every settle_by research clause that was not issued now has a line in the table above, so the next synthesis can tell what was left on purpose.

## What the critic found missing

A separate critic agent read the verdicts, the crossing and the follow-up list, and looked for what was missing. It raised 17 items ([`round-1-data/critic.json`](round-1-data/critic.json)). The resolver settled one itself (table row 17 below: proposed follow-ups not accounted for, now each in the not-issued table) and passed the other sixteen, wholly or in part, to the owner, the second wave or this synthesis. Those sixteen are given in full below, in the resolver's order, with what this synthesis did with each.

1. Field L (owner's interview, ticket #29) has not run, and the round has no evidence from it. It is the only first-hand route to Math Academy's principles and proof courses, and to the owner's earlier projects. It bears on H16, H23, P7, P9, Q78, Q100 and Q46. Ask the owner to schedule it before round 2.
   *Done here:* Said in the summary; scheduling the interview is in [Owner rulings](#owner-rulings-the-round-says-are-needed).

2. Fixed audience: most reports searched and found nothing. Scouting (line 1192) and teacher-and-peers (lines 230 and 347) record distance and open education, self-taught adults, mentoring and peer tutoring as not searched or not searched specifically, so the null is not exhaustive. I's follow-up (rank 7) runs those searches. Besides a prototype, the only other route is direct contact with members of the audience, such as interviews or a small survey like the L interview. That is the owner's decision.
   *Done here:* The searches are issued to field I (follow-up 7). Direct contact with members of the audience is put to the owner in [Owner rulings](#owner-rulings-the-round-says-are-needed).

3. Cross-cutting conflict for the synthesis: review and judging load. Clauses in H6, H7, H8, H9, H10, P4, P6, H20 and H22 each require a human or measured judge. Together they may describe a library that cannot be produced within one reviewer's budget (Q100; case study F12, our inference). Volunteer libraries stalled for lack of writers and editors: the Tricki and Arbital (C11, LS7, observation and founders' testimony). Owner rulings needed: Q136 (who writes; 'agents write everything' was never ruled) and Q137 (who checks the reviewer's command of the material).
   *Done here:* Set out as a cross-cutting ruling in [Owner rulings](#owner-rulings-the-round-says-are-needed), with Q100, Q136 and Q137. Field K's follow-up (1) lists the checks each content state requires.

4. Cross-cutting conflict: pooled data against a small audience and P1. Calibrated confidence (H22), the review scheduler (H23) and item calibration (Q77, Q109) all need data pooled across many learners. The '100 learners per item' figure is the author's testimony. Owner ruling needed: may Archē compute pooled parameters that are never shown? The fallback is authored rules plus the learner's own record. Its known cost: in a large simulation over logs, a set-level average did worse than pooled estimates.
   *Done here:* Set out in [Owner rulings](#owner-rulings-the-round-says-are-needed) as a ruling on pooled parameters that are never shown.

5. A short section on the fixed points, none of it read as overturning them. (a) 'Hours a day for years': I12 puts the sustainable core of the hardest work at about two to four hours a day, on testimony (Littlewood, Poincaré) plus one study of musicians, at low confidence. (b) Persistence: adults studying alone or part-time mostly stopped (LS3, LS11; observation of other populations). (c) 'Judged by the understanding itself': Q108 found no learner model for proof-based mathematics validated against an outside criterion, so the aim has no validated measure yet.
   *Done here:* Given here as information for the owner. None of it is read as overturning a fixed point.

6. Owner rulings to add, with their evidence: Q01 (whether a statement's several formulations are one unit, and by what sameness test: E favours one statement carrying its forms with typed relations; D finds no agreed identity test); Q18 (which moves earn technique units: the rules tried kept 3 or 16 of 33 moves); and Q44's ruling part (one proof or several in a first lesson; A's rider takes the research part).
   *Done here:* Listed in [Owner rulings](#owner-rulings-the-round-says-are-needed).

7. Method note on weighting testimony. C5 (mathematicians-accounts) finds that mathematicians' accounts leave out failures, false steps and private images. Individual-differences P8 adds, in part, that learners' beliefs about what helps them are unreliable. Recheck H2, H9 and H13, which rest largely on testimony, against this caveat. Raise no confidence.
   *Done here:* Applied: noted under H2, H9 and H13 and in [How this synthesis was made](#how-this-synthesis-was-made). No confidence was raised.

8. Bookkeeping: recount the distinct sources of every verdict on one convention. Make sources that carry the verdict the main figure, with all cited sources as a secondary figure. Merge Gonzalez2026 and QEDBench2026 in H22 (at most 157 on the all-cited count), and match other cross-report keys by author and year. Remove H12's sentence on a 'count convention for all six items'.
   *Done here:* Not done in this synthesis. Each count's convention is stated in [Verdicts in full](#verdicts-in-full), and H22's count is flagged. Left to the next synthesis.

9. Additions to verdict bases (no verdict word changes). J3 (Butler 2015, engagement only) goes to H16 and H23. I6 and P11 go to H15. C21 and C22 go to H17. Two rows flagged as disagreeing with a report's own table, decided from the text: the learning-systems row on H17 (line 337) is a weak sharpening, a product precedent with no outcome data, and the judging-proofs row on P8 (line 357) is not addressed, with the inference that Archē's Lean project may also need to host exercises' formal statements.
   *Done here:* Added after the critic under H15, H16, H17, H23 and proposal P8. No verdict word changed.

10. H12, H21 and H22: add A4 (Conway 1991, mature part-time Open University students who under-estimated what they had kept; Bahrick and Hall 1991, second-hand) and Fisher and Keil 2015 (adults over-rating their ability to explain their former major; one experiment plus an abstract). Self-report about past study errs in both directions. Extend H12's wording to state the assumed computational layer, and leave open whether it is checked at entry.
   *Done here:* Added after the critic under H12, H21 and H22. H12's sharpened wording is quoted unchanged; the extension is recorded as the critic's request.

11. Level dependence: rule-checked entry and the evidence on exercises, judging and self-explanation all come from introductory proof courses. Record this as a conflict on H20 and P8. E's rider measures how far Mathlib covers Archē's level.
   *Done here:* Noted under H20 and proposal P8. Field E's rider measures Mathlib's coverage at Archē's level (follow-up 4).

12. H20's conflicts: add J12 (weak transfer from checked entry to paper proofs, one course) and #12 F12's caveat that every study of checker limits had a grade at stake. J's follow-up (rank 10) searches further.
   *Done here:* Noted under H20. Field J's follow-up (10) searches further.

13. Accessibility: picture-only explanations would put units out of reach for blind readers, which changes the computed paths (H5, H15), not only the format. The round's evidence is one thin search (MathCAT, K12, low). Owner question: does accessibility belong to wave 1 or the second wave?
   *Done here:* Noted under H5 and H15; owner question in [Owner rulings](#owner-rulings-the-round-says-are-needed).

14. Age: add Kornell et al. 2010 (48 older adults, read in part), Maddox and Balota 2015 (read in part, word pairs) and Beier and Ackerman 2005/2006 (abstracts) to H22 and H23 as nearest-population evidence, at their read status. List change in adults' learning of mathematics over decades as unstudied.
   *Done here:* Added after the critic under H22 and H23. Ageing over a lifetime is listed as unstudied.

15. H24 and H19: add teacher-and-peers F12's split by motivation (company helped the less motivated and cost the more motivated time; one randomised study, Zhou 2023, plus testimony; low confidence) to their statements.
   *Done here:* Added after the critic under H19 and H24, and carried in R's rider (follow-up 3).

16. Not studied in round one (for the synthesis's list): (1) how the audience learns today from books (Gelfand's prefaces and Pólya and Szegő are testimony or unread; second wave or round 2); (2) demographic differences (C18, C23; an owner question); (3) language, meaning the language of 'Archē's own words' and terminology across languages (second wave); (4) H11's trigger clause and its named sources (round 2); (5) H8's research-contribution clause and H27's 'at full depth' (owner ruling or second wave); (6) long-term outcomes, since no controlled proof study runs past about three weeks (prototype).
   *Done here:* This is the round's list of what it did not study. The owner questions among them (demographic differences, H8's research clause, H27) are in [Owner rulings](#owner-rulings-the-round-says-are-needed).

The critic's 17 items in its own order, compressed (the numbering differs from the list above):

| # | Item | Why it matters | Passes inclusion test | Suggested action | What was done (by the resolver or here) |
|---|---|---|---|---|---|
| 1 | The fixed audience is never searched for as such: distance and open education and self-taught adults were not searched, and three sources nearest the audience were missing from the fetch list. | Calling the null exhaustive would overstate it in 'The fundamental approach' and let the stopping test pass without the audience question asked. | yes | One follow-up with three searches; add Wilkerson-Jerde 2011, Stylianou 2002 and Lew and Zazkis 2019 to the fetch list; tell the owner that only direct contact or a prototype reaches the audience. | Searches issued to field I (follow-up 7) and memoirs of learning alone to R's rider (follow-up 3); the three sources added to the fetch list; direct contact put to the owner ([Owner rulings](#owner-rulings-the-round-says-are-needed)). |
| 2 | Field L (#29) has not run, and which verdicts it could move is not said. | It is the only first-hand source for Math Academy's principles and proof courses, protection by later work, proposals P7 and P9, and Q100. | yes | Say that L waits; list H16, H23, P7, P9, Q78, Q100 and Q46; ask the owner to schedule it before round 2. | Said in the summary; the request is in [Owner rulings](#owner-rulings-the-round-says-are-needed). |
| 3 | The total load of human review and judging across the verdicts is never faced. | Together the verdicts may describe a library one reviewer cannot produce; volunteer libraries stalled for lack of writers and editors. | yes | List every clause needing a judge against Q100; issue a K follow-up on review throughput; put Q136 and Q137 on the ruling list. | Field K's follow-up (1) lists the checks each state needs; throughput measurements not issued (prototype); the conflict, Q136 and Q137 are in [Owner rulings](#owner-rulings-the-round-says-are-needed). |
| 4 | Q01, Q18 and Q44 are answered only in part and accounted for nowhere. | Q44 blocks the first lesson of every theorem with several proofs; Q01 sets the grain of units. | yes | Add Q01 and Q18 to the ruling list; give Q44's research part to field A. | Q44's research part is field A's rider (follow-up 6); Q01, Q18 and Q44's ruling part are in [Owner rulings](#owner-rulings-the-round-says-are-needed). |
| 5 | The two fixed points have no verdict lines, though evidence bears on both. | 'Hours a day' may mean two to four hours of the hardest work; persistence may need sustaining; the aim has no validated measure. | yes | Add a short section on the fixed points; account for the persistence questions to field I. | Given in item 5 of the list above, as information, not as a challenge to the fixed points; persistence issued to field I (follow-up 7). |
| 6 | H12 examines only the logic layer; evidence on adults returning after years is unused. | The audience may arrive years after its computational courses, and self-report about past study errs both ways. | yes | Add Conway 1991, Bahrick and Hall 1991 and Fisher and Keil 2015 to H12, H21 and H22; extend H12's wording. | Added after the critic under H12, H21 and H22; H12's wording is quoted unchanged and the extension recorded as a request. |
| 7 | The level gap: nearly all evidence on learning proof is from introductory courses. | H10, H20's formal route and proposal P8 depend on what can be stated in Lean beyond the entry level. | yes | Issue a Mathlib coverage check to field E; state the level dependence under H20 and proposal P8. | Coverage check is field E's rider (follow-up 4); level dependence noted under H20 and proposal P8; the search beyond the first course not issued (round 2 if a verdict turns on it). |
| 8 | The checker as a crutch: transfer from checked entry to paper proofs is weak or unknown. | If H20's one reliable route does not reach paper proofs, it serves the aim less than the verdict suggests. | yes | Search for studies of checker policies and transfer; add J12 and JP F12 to H20. | Issued to field J (follow-up 10); added after the critic under H20. |
| 9 | Testimony is weighted without the round's own caveat on it (C5); H2, H9, H6, H5 (structure), H7 and H13 rest largely on testimony. | Testimony-led verdicts (H2, H9, H13) may carry more weight than their basis supports. | yes | Cite C5 and field P's P8 in a method note; recheck H2, H9 and H13; raise no confidence. | Noted under H2, H9 and H13 and in [How this synthesis was made](#how-this-synthesis-was-made); no confidence changed. |
| 10 | Source counts follow two conventions, and H22 counts QEDBench twice. | Counts on two conventions cannot be compared across items or rounds. | no | Recount on one convention; merge the duplicate in H22; remove H12's 'all six items' sentence. | Not recounted here; each count's convention is stated in [Verdicts in full](#verdicts-in-full) and H22's 158 is flagged as at most 157; the recount is left to the next synthesis. |
| 11 | Some report rows are skipped by the verdicts, and two flagged rows were not decided. | Every flagged row should be decided from the report's text. | yes | Add J3 to H16 and H23, I6 and P11 to H15, C21, C22 and field F's row to H17, and judging proofs' inference to proposal P8. | Added after the critic under H15, H16, H17, H23 and proposal P8; no verdict word changed. |
| 12 | Accessibility is treated as if no verdict turned on it. | Explanations given only as pictures could change H5 and H15, and so the computed paths. | yes | Record the conflict; correct the not-issued reason; ask the owner. | Noted under H5 and H15; the resolver corrected the not-issued reason; owner question in [Owner rulings](#owner-rulings-the-round-says-are-needed). |
| 13 | Pooled data against a small audience and proposal P1. | H22's confidence, H23's scheduler and item calibration may need pooled norms that proposal P1 and the audience's size may not allow. | yes | Add a cross-cutting conflict; ask the owner about pooled parameters that are never shown; name the fallback. | In [Owner rulings](#owner-rulings-the-round-says-are-needed), with authored rules plus the learner's own record as the fallback and its known cost. |
| 14 | No verdict uses the evidence on age. | These are among the few adult-lifespan sources; nothing tested change over decades. | yes | Add Kornell et al. 2010, Maddox and Balota 2015 and Beier and Ackerman to H22 and H23; list ageing as unstudied. | Added after the critic under H22 and H23; ageing listed as unstudied (item 14 above). |
| 15 | Field R's split by motivation is left out of H24 and H19. | It is one of the few results on the audience's defining trait, commitment. | yes | Add it to H24, H19 and R's rider. | Added after the critic under H19 and H24; in R's rider (follow-up 3). |
| 16 | Areas the round did not study: books, demographic differences, language, H11's trigger clause, H8's research clause and H27's depth, long-term outcomes. | 'The fundamental approach' must list what was never looked at. | yes | Add a 'not studied in round one' list, each marked for round 2, the second wave, an owner ruling or a prototype. | Listed in item 16 above; the owner questions among them are in [Owner rulings](#owner-rulings-the-round-says-are-needed). |
| 17 | Further proposed follow-ups unaccounted: Larsen's guided reinvention and problem posing, the smallest G-study, holiday spacing and incubation. | The stopping test needs every proposal accounted for. | yes | Fold them into a field B rider or list each in the not-issued table with a reason. | Each has a line in the not-issued table with its reason: Larsen and problem posing wait on the fetches for H7 (fetch list item 14) and go to round 2; the smallest G-study is a prototype; holiday spacing and incubation wait on field B's retention follow-up (rank 5). |

## Sources for the owner to fetch

An unattended session cannot read sources that are paywalled, blocked or held only on paper. These are the ones on which a verdict or a follow-up most depends, in the resolver's order.

| # | Source | Reports that cite it | Why it matters |
|---|---|---|---|
| 1 | Learner-control meta-analyses: Karich, Burns and Maki 2014; Carolan et al. 2014; Landers and Reddock 2017; Scheiter's 2021 handbook chapter on learner control | [A](../learning-and-memory.md), [Sc](../scouting.md), [F](../learning-systems.md), [I](../motivation.md), [R](../teacher-and-peers.md) | They carry H14 and H19 (learner control has about no average effect; sequence control does least harm), read as abstracts only, with moderators such as prior knowledge unknown. A's follow-up (rank 6) should run after these. |
| 2 | Connecting-text studies: McNamara et al. 1996; O'Reilly and McNamara 2007; Ozuru et al. 2009 | [A](../learning-and-memory.md), [Sc](../scouting.md), [P](../individual-differences.md) | The only direct tests of whether connecting text helps newcomers and costs knowledgeable readers. Without them, A's answer to Q in 4.1 is inference. |
| 3 | Weber and Czocher 2019; Andersen 2017 and 2020 | [JP](../judging-proofs.md), [D](../philosophy-of-practice.md) | Weber and Czocher is the counterweight to Inglis 2013: mathematicians agreed above 98% on typical proofs, known second-hand. The Andersen interview studies concern acceptable gaps and refereeing. Both bear on what 'reviewed by a human' may claim (K's follow-up, rank 1). |
| 4 | Lawrence et al. 2023 | [JP](../judging-proofs.md) | The one randomised trial of checker submission policies, read as an abstract only and flagged 'Fetch'. It bears on #12's follow-up (rank 2) and J's (rank 10). Li 2023 is not needed: it was read in part from the full text and qualifies the report's own inference that a false pass is worse than a false fail. |
| 5 | VanLehn 2011 (human against computer tutoring) | [Sc](../scouting.md), [R](../teacher-and-peers.md), [F](../learning-systems.md), [G](../measuring-understanding.md) | It carries R's tutoring figures and the checker's place among step-level and answer-only tutors, and is known only through slides and other reviews. |
| 6 | Bahrick and Hall 1991 (with Bahrick 1984) | [A](../learning-and-memory.md), [G](../measuring-understanding.md), [Sc](../scouting.md) | The only lifetime study of retained school mathematics, known second-hand. It bears on H23, H12 (return after years) and B's follow-up (rank 5). |
| 7 | Candidate independent replications of proof self-explanation training: a 2016 Helsinki study; chapter 9 of a 2025 Springer volume; Samkoff and Weber 2015 | [B](../proof-learning.md) | Known only by title. They decide whether B3 (one group) holds, and with it H5's default and R's strongest stand-in. B's rider (rank 5) will try them first. |
| 8 | Kumar et al. 2023 / 2025 (AI explanations before or after an attempt) | [H](../ai-in-learning.md), [J](../neighbouring-crafts.md) | Abstract only, with no effect sizes, and the two abstracts differ. It is central to proposal P3 and H18. |
| 9 | Poulsen et al. 2024; Powers et al. 2010; Sommerhoff 2018 | [EX](../exercises.md), [JP](../judging-proofs.md), [B](../proof-learning.md) | Poulsen 2024 is the only design isolating proof ordering from reading. Powers 2010 and Sommerhoff 2018 are the two studies of transfer between validating and constructing proofs, and they disagree. All are abstract or second-hand only. |
| 10 | Mejía-Ramos et al. 2017 proof-comprehension tests | [C](../mathematicians-accounts.md), [B](../proof-learning.md) | The one reliable proof-comprehension test and a candidate outside criterion for the profile (Q108). Its facets (B6) are #13's nearest item templates (rank 9). The developers withhold it, so the owner may need to ask the authors. |
| 11 | Kalyuga and Sweller 2004 and 2005; Salden et al. 2010; Shareghi Najar et al. 2016 | [P](../individual-differences.md), [A](../learning-and-memory.md) | Whether routing on knowledge beats a well-designed fixed sequence: the conflict between A7 and finding P2 in the O x P crossing, which bears on H16 and H23, and on P's follow-up (rank 8). Accounts of the 2005 result disagree, and the 2010 abstract contradicts the conference version. |
| 12 | Pennycook et al. 2020; Gallegos 2026; Flores-Cruz 2026; Davies 2021 | [H](../ai-in-learning.md) | Studies of the implied-truth effect and of provenance labels, abstracts only. They bear on what state labels and authorship do to readers (K's follow-up, proposal P4, H8). |
| 13 | Matayoshi 2018, 2019 and 2020 | [G](../measuring-understanding.md) | ALEKS's forgetting models and the strongest candidate evidence for protection through later work (Q78, H23). The publisher refused access. |
| 14 | Zandieh and Rasmussen 2010; Alcock and Simpson 2017 | [B](../proof-learning.md), [EX](../exercises.md), [O](../abstraction.md) | The defining study central to H7, and the only possibly controlled study of writing one's own definition. H7's settle_by names both. |
| 15 | Zell and Krizan 2014; Preheim 2023 (dissertation) | [G](../measuring-understanding.md), [Sc](../scouting.md) | Moderators of self-insight, and the only candidate study on confidence calibration for proof items. They bear on H22's self-report clause and on the learner-as-judge route in #12's follow-up. |
| 16 | Hidi and Renninger 2006 | [I](../motivation.md) | What sustains a well-developed interest, the fixed audience's state, and which supports harm it. Abstract only. I8 and P's follow-up (rank 8) depend on it. |
| 17 | Open University retention reports (M208 and part-time pure mathematics) | [F](../learning-systems.md) | Blocked. They would show adults studying proof part-time over years, the nearest population to the fixed audience. I's follow-up (rank 7) needs them. |
| 18 | Wilkerson-Jerde and Wilensky 2011, 'How do mathematicians learn math?' (Educational Studies in Mathematics 78) | [B](../proof-learning.md), [O](../abstraction.md), [A](../learning-and-memory.md), [R](../teacher-and-peers.md) | The only study found of mathematicians learning unfamiliar mathematics (10 mathematicians and graduate students), and proof-learning's most important unread source. The author copy refused every request and the journal is paywalled. It is the nearest study to the fixed audience. |
| 19 | Stylianou 2002, 'On the interaction of visualization and analysis' (Journal of Mathematical Behavior 21) | [P](../individual-differences.md) | Mathematicians' use of visualisation and analysis: a study of mathematicians at work, near the fixed audience. Flagged FETCH and not opened. |
| 20 | Lew and Zazkis 2019 (undergraduates' at-home exploration of a prove-or-disprove task) | [B](../proof-learning.md) | Students working alone at home, the design nearest the audience among student studies. Seen by title only. |
| 21 | Siler and Willows 2014 | [O](../abstraction.md), [P](../individual-differences.md) | Field O's only lead on individual differences in concreteness, where O meets P. No abstract could be found anywhere, so it may need a library or an interlibrary loan. |
| 22 | Gelfand correspondence-school prefaces (Metod koordinat; Funktsii i grafiki) | [C](../mathematicians-accounts.md) | Key texts on a written preface and written replies for a learner without a teacher (C20, ticket #33), and on how the audience learns from books. They are held as djvu files in Russian, which no tool could open. |

## Owner rulings the round says are needed

Gathered from the verdicts' settle_by fields and from the critic's items. None of these can be settled by reading; most follow-ups supply evidence for them. 'Q' numbers are the case study's questions.

| # | Ruling needed | Items | Evidence one way | Evidence the other way |
|---|---|---|---|---|
| 1 | Whether understanding has further legs (intuition; abilities, a 'can do' leg; conversion between forms), and what 'illuminates' means | H1 | Mathematicians' testimony on intuition (Thurston, Hadamard, Tao); field D names abilities | Field D's sources dissent (Khalifa, Sullivan); O10 found no evidence that understanding needs every form; nothing measures 'illuminates' |
| 2 | What 'depth' and 'the point' mean | H2 | Thurston's many ways of thinking about one idea (testimony) | Nothing tests 'concentrated around a point'; the case study could not say what the point is |
| 3 | Which moves earn technique units (Q18); whether 'ranks just below theorems' is a value judgement | H3 | Crafts teach with a technique's name (field J, testimony) | The rules tried kept 3 or 16 of 33 moves; agreement on technique labels 0.24 to 0.52 |
| 4 | The kinds of unit, typed records and connections, and a grain rule; whether a statement's several formulations are one unit (Q01) | H4, H6, H9, proposal P5 | Field E favours one statement carrying its forms with typed relations | Field D finds no agreed identity test; four design cuts of one theorem gave 83, 40, 38 and 40 units |
| 5 | The rule for 'within reach'; what counts as an explanation; one proof or several in a first lesson (Q44) | H5, H15 | Prompted comparison helps (mostly pupils); comparison at first meeting beat a day later at a slower pace | When to compare and the order of original and modern proofs are open; no reach rule was tested |
| 6 | How proof sameness is recorded (pair records with a derived grouping) and on which packaging axes | H6, H9 | Experts split idea from packaging; formal proofs state packaging | No agreed sameness test; formal criteria collapse or are too fine |
| 7 | The rule for admitting further proofs; which measure of 'simpler'; whether provenance sets the check standard | H8 | Mathematicians let authorship shape checking (Weber 2008, n = 8; Inglis 2009); pi-Base's written policy | No study of mathematicians varied machine against human authorship; six measures of 'simpler' gave four orders |
| 8 | What each content state may claim; Archē's own identifiers; formulas stored as structure | H10, proposal P4, H8 | Audits find formal statements often unfaithful; review is rarely line by line | All reports want visible states; field K's provisional ruling waits on follow-up 1 |
| 9 | What warrant a unity needs; adopting 'no common reason is known'; one unit or a bridge | H9 | Lange's uniform-proof account (contested) | One second-hand case where a unification measure disagreed with a mathematician; no learners |
| 10 | Under the fallback, which source governs; adding pi-Base and ProofWiki; house rulings on terms; which drafted lists validate importance | H11 | Use counts rank a syllabus's definitions well (AUROC 0.86) | Theorems weakly (0.65); one unreviewed preprint; our computation cannot be rerun |
| 11 | Whether bounded pieces (a sheet, a cycle, a dated target) may be marked complete | H13, H21, proposal P7 | Daf Yomi and the Geluk examinations mark completion | Havruta and lectio do not; activity fell after a badge was earned |
| 12 | What a lock does (Q38) and the unlock thresholds (Q37) | H14, H15 | Mastery locks helped (Kulik 1990), confounded with checked practice | Learner control is harmless on average; School 57's gates have no outcome data |
| 13 | What the honours-degree reference means | H16 | none found | Not validated as a target (Bosch et al. 2021) |
| 14 | Whether 'always choose' covers review and method | H19 | Learners misjudge spacing and drop items too early (controlled, non-mathematics) | Choice is harmless on average and serves autonomy |
| 15 | The standard of rigour for judging proofs; H20 against proposal P3 for free prose; whether a prepared model run locally counts as AI at use | H20, H22, proposal P3 | Free-prose judges passed 38 to 46% of flawed proofs; live AI raised homework but not unaided exam scores | Formal entry is checked but burdens beginners; part of a 'false pass' is a choice of standard (QEDBench's 0.9 tier) |
| 16 | How much weight an upload carries; dated targets against hidden hours | H21, proposal P7 | Self-report is weak; Math Academy's makers bar profile edits | Monitoring against a goal raised attainment (health goals) |
| 17 | Whether system-chosen delayed probes count as ordinary work (Q78) | proposal P2, H22 | Assisted and immediate performance overstate unaided skill | Probes may be felt as examinations; nothing shows dedicated checks are necessary |
| 18 | Whether computing pooled or normed learner parameters, never shown, or comparative judgement, breaks proposal P1 (Q77, Q109) | proposal P1, H22, H23 | Calibrated confidence and review schedulers need pooled data; in a large log simulation a set-level average did worse than pooled estimates | Authored rules plus the learner's own record have tutor precedents (field P's P2, field G's G5); the audience is small |
| 19 | Whether company is a goal of the platform, and what 'matching profile' means | H24, H19 | Small groups favoured staying enrolled (d = 0.46) | Random pairing rarely led to a meeting; company cost the more motivated time (one study) |
| 20 | Whether judged evidence in the profile may depend on payment | H25 | Judging costs a fraction of a cent to several dollars a proof | Paid judging would leave a non-paying learner a thinner profile (inference) |
| 21 | Connection types, the sense of 'uses' and the reading of 'explains' | proposal P6 | Formal libraries check cited lemmas mechanically | Most compiler edges are infrastructure; six of ten connection types needed their own form of reason |
| 22 | Whether to also offer alternatives to Mathlib's Archive | proposal P8 | The Archive holds a second proof (two squares) | Maintainers take one only 'very very rare[ly]' |
| 23 | What a route contains (techniques, second proofs, examples) | proposal P9 | A blueprint for one target was formalised in about three weeks | Routes of statements and proofs never asked for a technique or an example (case study) |
| 24 | Who writes (Q136), who checks a reviewer's command of the material (Q137), and the review budget (Q100) | H6 to H10, H20, H22, proposals P4 and P6 | Many verdicts now require a human or measured judge | Volunteer libraries stalled for lack of writers and editors; the case study found review nobody budgeted |
| 25 | Whether to state the solitary-learner assumption as a hypothesis | H19, H24 | Some strong mathematicians learned largely alone (testimony) | Every formation found involved a teacher or partner; no stand-in tested beyond weeks |
| 26 | Whether accessibility belongs to wave 1 or the second wave | H5, H15, H10 | Explanations given only as pictures would put units out of reach for blind readers | The round's evidence is one thin search (MathCAT) |
| 27 | Whether demographic differences belong to wave 1 | none yet; field P did not treat them | Inquiry-oriented abstract algebra showed gains for men but not women (C18) | Inquiry-based learning's self-reported gains were mainly women's (C23); both in graded settings |
| 28 | Schedule field L's interview (#29) before round 2; decide whether to contact members of the audience directly (interviews or a small survey) | H16, H23, proposals P7 and P9 (Q78, Q100, Q46) | L is the only first-hand route to Math Academy's proof courses and the earlier projects | Besides a prototype, nothing else reaches the fixed audience |
| 29 | H26, H27 and H8's research-contribution clause stay out of scope, or are ruled | H26, H27, H8 | none examined | none examined |

## Stopping test

Ticket #30 words the test this way: "the loop stops when a synthesis changes the verdict on no hypothesis and raises no follow-up that passes the inclusion test". The vision statement adds that the loop also stops after three follow-up rounds.

The baseline for round one is the vision statement of 29 November 2026, in which every item is untested. Against it, 34 of 36 verdicts changed: every item except H26 and H27, which were not examined. Ten follow-ups pass the inclusion test ([Follow-up questions issued](#follow-up-questions-issued)). Both conditions for stopping fail, so the loop continues to a follow-up round. This is follow-up round one of at most three.

The separate critic looked for what is missing. Its items add follow-up work, owner questions and notes on the verdicts; none removes a change or a follow-up ([What the critic found missing](#what-the-critic-found-missing)). For the next synthesis, a verdict counts as changed only if its verdict word differs from the one in the table above.

## How this synthesis was made

**Inputs.** Round one ran from 30 November 2026 17:51 UTC to 1 December 2026 about 01:30 UTC. Eighteen report tickets were merged (#12, #13, #14 to #28, and #33), every one written on Opus 5.5. Field L (#29, the owner's interview) waits for the owner and is not included. The inputs were those 18 reports plus the scouting report (#10) and the first case study (#11): 20 digests, one agent each.

**The workflow.** The main synthesis workflow ran 26 agents on Opus 5.5 (about 4.47 million subagent tokens and about 1 hour 45 minutes, by the orchestrating session's own count; these figures are not in `round-1-data/`):

- 7 verdict drafters, one per group: H1 to H3, H4 to H7, H8 to H11, H12 to H17, H18 to H21, H22 to H27, P1 to P9;
- 7 skeptics, one per group, each trying to show the drafted verdicts wrong, overstated or unsupported;
- 7 revisers, who answered every objection and revised the verdicts;
- one agent crossing fields O and P;
- one follow-up selector and one follow-up skeptic;
- one separate completeness critic;
- one resolver, who settled the follow-ups, the objections and the critic's items.

The orchestrating session then wrote this file from the workflow's output, adding the critic's requested evidence to the verdicts as labelled notes.

**Cost of round one at list price** (from the orchestrating session's records, which are not in `round-1-data/`). Reports about $2,250 (about $125 each), plus $96 for two sessions stopped on Fable and $18 for one fix session. The orchestrating session cost about $210 up to the start of the synthesis.

**Data files** (in [`round-1-data/`](round-1-data/)):

| File | What it holds |
|---|---|
| `digests/` | One structured digest per report (20): hypotheses, key findings, proposed follow-ups, questions for other fields, unread critical sources, blocking questions, cross-field tensions, evidence on the fixed audience. |
| `matrix.md` | Each report's bearing on each hypothesis, built by script from the digests. |
| `by-hypothesis/` | One slice per item (36): every digest row that bears on it. |
| `pooled-*.json` | The digests' fields pooled across reports (key findings, blocking questions, cross-field tensions, fixed-audience evidence, proposed follow-ups, questions for other fields, unread critical sources). |
| `verdicts.json` | The 36 final verdicts, each drafted, attacked and revised: verdict, statement, sharpened wording, basis, distinct sources, strongest evidence, conflicts, confidence, settle by, objections answered. |
| `cross.json` | The crossing of fields O and P: agreements, conflicts, design consequence, prototype tests, hypotheses touched. |
| `followups.json` | The selector's first list (eight follow-ups, not-issued proposals, fetch list). |
| `followup_objections.json` | The follow-up skeptic's 21 objections. |
| `critic.json` | The separate critic's 17 items of what is missing. |
| `resolved.json` | The final ten follow-ups in rank order, the answers to every objection and critic item, the proposals not issued, the sources for the owner to fetch, and the critic items passed to the owner or the second wave. |

**Limits.**

- One model family wrote every report, digest, verdict, objection and answer. The skeptics and the critic are separate agents, not independent minds.
- The verdicts rest on the digests, checked against the reports themselves at disputed points (rows marked as disagreeing with a report's own table were decided by reading the report). They were not re-derived from every source.
- The counts of distinct sources are approximate. They follow two conventions, all sources cited or only those that carry the verdict, and the critic found at least one double count ([What the critic found missing](#what-the-critic-found-missing)).
- Testimony is weighted below observation. Field C's C5 found that mathematicians' accounts leave out failures, false steps and private images, and field P's P8 that people's beliefs about what helps them are unreliable. Verdicts resting largely on testimony (H2, H9, H13) carry that caveat; no confidence was raised for it.
- The crossing of fields O and P was written by one agent and no skeptic attacked it; the critic only looked for what it missed. Its agreements and design consequence carry that limit, and it should be put to a skeptic in the next synthesis.
- The evidence comes mostly from school pupils, non-mathematics undergraduates and introductory proof courses. Nothing studied the fixed audience.
