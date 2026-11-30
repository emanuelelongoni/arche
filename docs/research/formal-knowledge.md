<!-- STATE
Milestone: sweep batch 1 folded into a first draft of findings (30 November 2026, about 20:40 UTC). Session started 19:42 UTC.
Done: plan; sweep batch 1 (workflow run wf_e6158021-681: S1 formal libraries, S2 networks and importance, S5 discovery programs), folded below as E1 to E11.
Running: sweep batch 2 (workflow run wf_3338b7d2-504: S3 databases, classification and work identity; S4 structures other than a graph; S6 matching text to formal statements and proof identity).
Next: fold batch 2; completeness critic and follow-ups; summary, question table, sources, left out; push draft; attack by about five agents; corrections; check that corrections appear; final.
Scratch notes and downloaded sources live outside the repository and do not survive the machine; only what is folded into this file does.
-->

# Field E report

*Draft. Findings from the first half of the sweep only. The summary, the case study's questions, the sources and the attack are still to come.*

## 1. What this report is, and how to read it

### 1.1 Scope

Field E is formal and structured mathematical knowledge: proof assistants and their libraries, databases of mathematics, and structures other than a graph. This report surveys the field for what could change Archē's fundamental approach. It maps the structures other than a graph and names those the second wave should assess; it does not assess them.

### 1.2 Labels

H1 to H27 are the hypotheses of the vision statement. P1 to P9 are its nine unruled proposals, numbered as in the first case study (section 1.2 there): P1 no points or streaks; P2 the profile drawn from ordinary work; P3 AI spent when a unit is made; P4 three visible content states; P5 a unit is one thing of exactly one kind; P6 every connection carries a checkable reason, and "no connection is known" can be said; P7 estimated hours choose routes; P8 alternative formalised proofs live in Archē's own Lean project; P9 gaps on learners' routes set the build order. Q01 to Q165 are the case study's questions; 62 of them are routed to field E. E1, E2, … are this report's findings.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence (controlled study, observation, expert testimony, our own inference), who was studied, the hypotheses it bears on, and the sources. Most of this field studies texts and software, not people. Such evidence is labelled "observation; other: a formal library, no people studied" or similar. Where people were studied, the population is named exactly. "Our own inference" marks what this report concludes and no source states.

### 1.4 How sources were read

Each source carries one of: read in full (the whole text was downloaded and read); read in part (the sections are named in section 9); abstract only; search snippet only; summary only (fetch tool); recalled, not opened. No label was upgraded. Figures computed for this report over downloaded files are marked "our count".

## 2. Findings

### A. Formal libraries as a source and as a check

#### E1. Mathlib keeps one proof of each result; a better proof replaces the old one

**Found.** Mathlib's maintainers describe it as "a library of theorems with verification that they are true, and not as a library of proofs" (Wieser, 2025). When a better proof arrives the old one is removed; a second proof goes into the separate Archive folder "very very rare[ly]" (Rothgang, 2026). A different proof can enter only as a differently generalised statement, or as the general theory it builds, which then stays without the proof itself (Carneiro 2021; Rothgang 2026). After quadratic reciprocity was reproved, "the old proof was completely removed", though "the ingredients of the combinatorial proof are still there" (Dillies, Stoll, 2025). No written policy page says this; it is the maintainers' stated practice. Wiedijk's list of 100 famous theorems records Lean at 100, HOL Light 99, Isabelle 95, Rocq 80, Metamath 75 and Mizar 71, and lists at most one formalisation per system per theorem; where Mathlib's own index points to several independent Lean proofs of one theorem, they sit in separate outside repositories. At the pinned commit, the Archive holds 87 files; one theorem met by chance (the sum of prime reciprocals diverges) is formalised twice there and in the main library, both times by Erdős's proof, in two statement forms. Whether the Isabelle and Mizar libraries keep several proofs was not checked; Mizar's revision tools remove duplicate equivalent theorems (Bancerek and others, 2018).

**Bears on.** P8 (supports its premise for Mathlib), H5, H6, H8, H10; Q102, Q122.

**Means for Archē.** The upstream library cannot be the home of H5's many proofs, and an anchor tied to an upstream proof can lose that proof without notice when it is replaced. Alternative proofs need a home Archē controls (P8), or outside archives it does not, such as Mathlib's Archive or Lean Pool, a separate archive that keeps finished formalisations building against current Mathlib (S1-c24) `[our own inference]`.

**Confidence.** High for Mathlib's practice; untested for the other libraries.

`[expert testimony (maintainers, chat archives 2021–2026) and observation of the library at the pinned commit; other: one formal library, no people studied; bears on P8, H5, H8, H10; sources ZulipDiffProofs, ZulipRedundancy, ZulipFormalizingDiff, ZulipAltProofs, MathlibPin, Freek100, Bancerek2018]`

#### E2. The formal libraries fix defaults that are not the taught ones, and their generalisation is tuned for a library, not a learner

**Found.** At the pinned commit, Mathlib defines a compact set by filters; separation is left out of compactness ("sometimes included … especially in the French literature, but we do not include it here"); the product of two spaces carries the coarsest topology making both projections continuous, and n factors are functions on an index type. The cover form is one theorem, `isCompact_iff_finite_subcover`, whose covers are indexed by a type in the same universe as the space, a restriction no learner sees; `IsCompact.prod` is proved by ultrafilters. Mathlib "intentionally has very high standards (on generality …)" and, "if it breaks a tie, … uses the proof which holds in greater generality" (maintainers). A linter flags hypotheses a proof does not use, to catch "free" generalisations (Baanen and others, 2025). The Mizar developers warn that dropping assumptions automatically "could be dangerous": a generalised "odd" made π odd, "as it is not even" (Bancerek and others, 2018). Tau Ceti, the second formal library H11 names, is by its own description a library "implemented and maintained by AI contributors, subject to adversarial review", which "always defers to design decisions made in Mathlib", "won't push material upstream", says that "AI formalized definitions are, a priori, untrustworthy", aims at what "graduate students at a subject-specific conference" would know, and states that it "is not trying to improve the state of the art for curation, clarity, and understanding: those are explicitly human activities".

**Bears on.** H11 (its formal fallback is not neutral), H10, H15; Q103, Q104, Q115, Q131, Q150, Q152.

**Means for Archē.** The case study's F9 is confirmed and extended: the formal half of H11's fallback brings Mathlib's choices by default, at greater generality than is taught, and Tau Ceti disclaims the curation that Archē's aim needs. A taught statement anchored upstream will often be a special case of the anchor, which favours a restatement derived in Archē's own project (Q131, option b). Stating a lemma with exactly the hypotheses its proof uses (Q152, option a) has tool support, but needs a human check against absurd generalisations `[our own inference]`.

**Confidence.** High for what the sources say and the pinned library holds.

`[observation of the pinned library and of project documents; expert testimony (maintainers' and developers' descriptions); other: formal libraries, no people studied; bears on H11, H10, H15; sources MathlibPin, MathlibContribute, ZulipDiffProofs, Baanen2025, Bancerek2018, TauCeti2026]`

#### E3. A formal library's names are not permanent identifiers; at the pin they change at about 850 a month

**Found.** Mathlib's style guide allows deprecated names to be "deleted after 6 months", and allows, while discouraging, renaming X to Y and W to X in one change, in which case "no deprecation attribute is required for X": an old name can come to denote another statement. Our count at the pinned commit (22 November 2026): 6,141 live deprecation markers, all but two dated from May 2026 on, about 850 a month, against roughly 262,000 declarations by a rough count, so about 0.3% renamed or retired a month. This is a lower bound on change: a statement changed under an unchanged name leaves no marker. Mathematical Components keeps deprecations "for at least one release" and tries to keep them "at least two years". The Isabelle Archive of Formal Proofs freezes released entries to the stable Isabelle release, archives every old version, and sends "major non-monotone changes" to a new entry. Across four Isabelle versions and over 21,000 of its theories, half of all 12,079 compatibility issues were references to facts that no longer existed, and renamed or moved components were the commonest root cause in a sample of 418 (Luan and others, 2025). The Mizar library has "no absolute names" for its items. Mathlib itself links declarations to outside identifiers that are meant to be permanent: at the pin, 592 Stacks-project tags, 18 Kerodon tags and 168 Wikidata identifiers; one Stacks attribute even names which of two proofs is followed. A 2026 preprint stores each human decision about a formal statement with a fingerprint of the statement "as Lean elaborated it" and of the definitions it depends on; over 229 pairs of Mathlib revisions it kept 12,780 of 12,898 such records and sent back the rest, where text comparison missed at least 38 of 118 changes or sent back at least 13 times as many (Che and others, 2026; synthetic records on a stratified sample, not a churn rate).

**Bears on.** H10, P4; Q11, Q107, Q135, Q164.

**Means for Archē.** An anchor is a name in a library that renames hundreds of declarations a month and may reuse a name. Archē's identifiers must be its own; an anchor needs a check of meaning, not only of existence, at every bump. A "reviewed" state can be tied to a fingerprint of the elaborated statement, so that a bump re-opens only the reviews whose meaning changed. AFP's model, a frozen learner-facing release with development behind it, is one answer to Q107 `[our own inference]`.

**Confidence.** High for the policies and our count; medium for the size of churn (one commit, lower bound); the fingerprint result is one unreviewed preprint.

`[observation (our count at the pinned commit; an empirical study of AFP; one preprint's evaluation) and expert testimony (written policies); other: formal libraries, no people studied; bears on H10, P4; sources MathlibStyle, MathlibPin, MathComp, AFP, Luan2025, Bancerek2018, ProofPatch2026]`

#### E4. "Checked against Lean" splits into states per statement and per proof, local and transitive; states set by hand drift

**Found.** A Lean blueprint (leanblueprint, Massot), the format of the large formalisation projects, ties each informal statement and each informal proof to Lean names. `\uses` lists labels "necessary to state the definition/theorem or only in the proof"; `\leanok` claims an environment "fully formalized", where an environment "could be either a definition/statement or a proof"; `\mathlibok` marks what is already upstream. Its dependency graph shows eight states (stated, can state, not ready, proved, can prove, defined, fully proved, in Mathlib). The checker of names confirms only that a name exists. In the polynomial Freiman–Ruzsa project a result's proof was "locally complete" while a lemma it rested on was not yet proved, and formalising found a hypothesis ("non-empty") the informal statement had left out; the blueprint "does not automatically verify the proof … so we have to manually update the blueprint" (Tao, 2023). When five projects' blueprints were regenerated from their Lean code, the hand-kept data were found to have drifted: unused nodes, missing dependency edges, `\uses` and `\leanok` kept on statements but not proofs, results upstream not marked so, and one statement found "semantically incorrect, as its AI-generated proof did not depend on surrounding lemmas"; nodes that exist only in prose "must still be managed manually" (Zhu, Monticone, Avigad, Welleck, 2026).

**Bears on.** P4, P6, H15, H10; Q101, Q125, Q153; case-study F1.

**Means for Archē.** P4's single "machine-checked" state is too coarse. Practice already distinguishes a statement formalised from a statement proved, a proof complete locally from one complete down to the axioms, and "needed to state" from "needed to prove", which is H15's split and the case study's F4. A human "to read this you must know" list can be compared with the dependencies of its formal proof where one exists: the comparison catches missing and dead entries. For prose with no formal counterpart it offers nothing, and states kept by hand drift unless derived from the formal side `[our own inference]`.

**Confidence.** High for what the formats do; medium for the drift (case reports by a tool's authors, no counts).

`[observation (tool documentation; case reports) and expert testimony (a project lead); other: formalisation projects and their mathematicians, no learners; bears on P4, P6, H15, H10; sources LeanBlueprint, Tao2023PFR, Zhu2026]`

### B. Networks, importance and prerequisites

#### E5. The dependency graph a proof assistant records is not a map of prerequisites

**Found.** In Mathlib's full compiler graph at one commit of February 2026, 74.2% of dependency edges "are invisible in the source code": the elaborator, the part of Lean that fills in what an author leaves implicit, inserted them. Edges split 8.1% from statements only, 43.9% from proofs only and 48.0% both. The most-cited declarations are language machinery (`OfNat.ofNat`, in-degree 89,936; `Eq.refl`, 69,580), and the authors note that the Chinese Remainder Theorem is not in the top 100. In-degree, PageRank and betweenness, three common measures of a node's centrality, give top-ten lists with "almost no overlap". The authors propose the edges not inserted by type-class search as "a closer proxy for human-intended dependencies", but do not test it, and their two-way split has no class for references that tactics insert (Li, Peng, Severini, Shafto, 2026). Lean users say the same in plain words: "the logical dependency order is not necessarily the pedagogical dependency order. We do not learn real numbers after Cauchy sequences, quite the reverse!"; Mathlib "does single variable calculus after multivariable calculus" (Lean community forum, 2023). Formal practice separates several meanings of "dependency" (logical against pragmatic, explicit against implicit) and can compute a minimal set by removing an item and re-checking (Alama, Mamane, Urban, 2012).

**Bears on.** H10, H15, H11, H5, P6; Q15, Q111, Q125.

**Means for Archē.** Lean dependencies cannot stand in for prerequisites. They overshoot (machinery, inserted edges), follow the library's general-first order, and, with one proof per result, cannot show alternative proofs. Two narrower uses survive. A formal proof's dependencies can check a human list (E4). And for a proof in Archē's own project, "P does not use X" has a certificate: P still checks with X removed, relative to a chosen meaning of "use" (Q15) `[our own inference]`.

**Confidence.** High that the raw graph is not a prerequisite map. The Mathlib network figures rest on one preprint, produced with AI assistance, with internal inconsistencies (two node counts, two lengths of its longest chain, and two different "most-cited" declarations).

`[observation; other: a formal library at one commit, no people studied; expert testimony (forum, informal); bears on H10, H15, H11, P6; sources Li2026, ZulipDepGraph, Alama2012]`

#### E6. Only one study has checked a network measure of importance against what people singled out, and the network measures were the weakest it tested

**Found.** One preprint (Gangloff, November 2026) asks which Mathlib theorems people single out: those the library's own module documentation marks as main results; those linked from four curated lists (Wiedijk's 100 theorems, its extension to 1,000+, an overview by area, and the topics of an undergraduate curriculum, pooled); and those given a name. Within each subfield, it measures how well a score ranks the singled-out theorems above the rest (an AUROC, where 0.5 is chance and 1 perfect). On the curated lists, measures of later use (number of hand-written users; PageRank on the use graph) reach 0.630; the depth of the chain of results beneath a theorem, 0.715; a weighted profile of features computable when the result is first stated and proved (sizes, proof against statement, depth, breadth of sources, novelty), 0.833. Adding the use measures to that profile changes it by −0.001 to +0.003. A language-model judge leads on curated lists, the undergraduate curriculum included, because "what it knows is the canon, the results that are taught, surveyed and listed as landmarks". For definitions the picture reverses: the features of a definition when written reach only 0.609 against the 2,735 definitions documented as main ones, use reaches 0.677, the judge 0.549: "theorems are thus valued for what they contain and definitions for what they enable". No AUROC is given for the undergraduate list alone, and the lists barely overlap. Every other ranking found lacks a human reference: the Mathlib network study checks its centralities only against whether an author typed `theorem` rather than `lemma` (in-degree 1.47 times higher; over a third of declarations marked `theorem` have no citations); PageRank on HOL Light was judged by how often an automated prover succeeded (41.4% of problems with 128 premises, against 46.2% with 512 for the best direct measure); a ranking of 1.88 million theorems from arXiv papers, with edges extracted by a language model, reports no validation; and a study of the link networks of Wikipedia, MathWorld and the DLMF defined its "relevant" set from the very features it tested, "in the absence of" a group of experts.

**Bears on.** H11 (goes against "importance is derived from the network", as worded, for theorems), H16, P9; Q48, Q49.

**Means for Archē.** "Importance derived from the network" has no validated form. Against human selections, use counts and PageRank are the weakest measures tried, and what curricula contain is partly a fact about the community (the canon) that no graph holds. For definitions, use is the best signal found, so H11's network fits definitions better than theorems. A computed canon would need inputs from outside the graph, such as syllabi or a judge spent when the library is made (P3) `[our own inference]`. None of these measures is relative to a learner's goal, as H11 asks, and none was tested on learners.

**Confidence.** Medium that network measures alone are weak at picking what people single out: one unreviewed single-author preprint, written with AI assistance, on one library version, using recorded selections as a proxy. High that no other check against a human reference was found.

`[observation (retrospective analysis of recorded selections); mathematicians (their recorded selections in one formal library and its lists), and other: formal libraries and language models, no learners; bears on H11, H16, P9; sources Gangloff2026, Li2026, Kaliszyk2014, Berczi2025, Gonzaga2014]`

#### E7. The "undergraduate list mapped to Mathlib" is one national examination programme, mapped topic by topic, with no edges and no techniques

**Found.** The list's own header says its topics were "originally gathered from" the 2020 programme of a French competitive examination for teachers (the source is a French ministry document; that it is the agrégation externe is recalled, not opened). Our count on the file as fetched on 30 November 2026: 566 topic entries, 436 mapped to a declaration, 408 distinct declarations, many of them definitions or instances. It has no prerequisite edges, and no entry is named as a proof technique. Compactness appears as "compactness in terms of open covers (Borel-Lebesgue)"; neither the finite-product theorem nor Tychonoff's theorem is listed. Mathlib's list of 1,000+ theorems has 1,199 entries keyed by Wikidata, 220 with a declaration; the list of 100, 78.

**Bears on.** H11, H12, H16; Q48, Q49.

**Means for Archē.** This reference can test which statements a ranking puts first, for one country's programme. It cannot test prerequisite edges or techniques, and it is not H11's "union of leading programmes". Q49's option (a), frequency in surveyed syllabuses, has no survey to start from, and none can include a technique `[our own inference]`.

**Confidence.** High (our count on the file; commit not recorded).

`[observation (our count); other: a curated list, no people studied; bears on H11, H12, H16; sources MathlibYAML]`

#### E8. Prerequisite edges computed between concepts reach about 70% agreement with human labels, but people agree with each other only moderately, often judge dependence to run both ways, and no such check exists for a formal library

**Found.** No study found compares a formal library's prerequisite edges, compiler-derived or written by hand, with a syllabus order, a textbook order or expert-annotated pairs. The education literature does compare computed edges with human labels, between concepts the size of a Wikipedia article. On 658 mathematics concept pairs from one university's course pages, checked by two experts (75 of them prerequisites), a measure built from how two Wikipedia articles link to each other reached 73.9% accuracy and F1 71.9 (F1 balances precision and recall; 100 is perfect) (Liang and others, 2015). On calculus concepts from online courses, three annotators agreed with κ = 0.59 (κ measures agreement beyond chance; 1 is perfect), and the best classifier reached F1 71.1 against their labels (Pan and others, 2017). On statistics topics, judges' ratings correlated at only 0.36, and they "marked many pairs of concepts as being at least somewhat co-dependent" (Gordon and others, 2016), while the tools assume prerequisites form a strict order with no cycles (Liang and others, 2018).

**Bears on.** H15, P6, H17; Q111, Q125.

**Means for Archē.** A "correct" prerequisite list is not well defined even for introductory calculus: any check of computed or written edges against people has a noisy reference, near κ = 0.6. People see mutual dependence where the tools and the formal libraries see a strict order. The cycles the case study met among alternative proofs (Q111) are therefore not an artefact of its design, and no source read offers a rule of well-foundedness for them `[our own inference]`. None of this concerns theorems or proofs at university level.

**Confidence.** Medium for the figures (several small datasets, school and introductory college level); high that no comparison for a formal library was found.

`[observation (algorithms scored against labels; annotator agreement); other: course pages and concept maps labelled by domain experts, students of the subject, crowd workers and NLP graduate students; no learners studied; bears on H15, P6, H17; sources Liang2015, Pan2017, Gordon2016, Liang2018]`

### C. Programs that make definitions and conjectures

#### E9. Criteria of interest have been checked against what people singled out only weakly for theorems, and barely for definitions; no mathematician has rated a machine's definitions or conjectures in any study found

**Found.** *For theorems.* Theory-exploration tools inside proof assistants were checked against the lemmas of Isabelle's libraries, taken as the benchmark of what is interesting: IsaCoSy reached recall 83% and 100% with precision 63% and 38%, on benchmarks of 12 and 9 theorems (Johansson, Dixon, Bundy, 2011); HipSpec, built on QuickSpec, precision 80% and 90%, recall 73% and 100%, on the same sets, its authors noting that this "assumes that the Isabelle library is so well-designed that it contains exactly all interesting properties and nothing more" (Claessen and others, 2013). The criteria are structural: generate only terms not reducible by what is known, keep what is "difficult to prove", drop what follows by routine reasoning. The one large check is E6's: a profile of features of statement and proof, fitted to Mathlib's recorded selections, ranks them at about 0.78 to 0.83; no single feature does as well, and the newest single criterion, proof length over statement length (Patel and others, 2026, validated only against later use), reaches about 0.67 to 0.69. Among close variants of one theorem, the profile picks the one mathematicians kept in 33% of groups, against 21% by chance, and the gain does not generalise. *For definitions.* The HR program re-invented 9 of 20 group-theory definitions its authors chose from one unnamed textbook, missing every subgroup notion; no precision was reported (Colton, Bundy, Walsh, 1999). A 2025 learned system was scored on how many of 180 items from a list built from one number-theory problem book (definitions and theorems mixed, some redundant) it rediscovered in a run: hand-set measures of interest did little better than random (random 4.68; novelty 4.50; parsimony 4.94; comprehensibility 8.23, on one starting theory), and the best learned measure about 24 on another (Tsoukalas and others, 2025). Gangloff's preprint finds nothing in a definition's form that predicts whether it is singled out (E6). A 2000 survey of the measures says plainly that "it is not … in the scope of this paper to give psychological validation", and that "the true interestingness of results and definitions … may only come to light much later" (Colton, Bundy, Walsh, 2000). One study compared language models with people on the interest of *problems*: the models "largely fail to match the distribution of human judgments"; the raters were crowd workers with college mathematics and olympiad competitors (Mishra and others, 2025).

**Bears on.** H7, H11, H8, H18; Q48, Q122.

**Means for Archē.** No computed criterion of worth for definitions or conjectures has been validated against mathematicians; for theorems, the only validation is retrospective and against library selections. If the library ranks definitions, conjectures or proofs by a computed score, the score is an untested hypothesis `[our own inference]`.

**Confidence.** High that no rating study by mathematicians was found (twelve searches); medium on the figures, most of which are the systems' authors' own, on tiny benchmarks.

`[observation (software scored against human-made lists); other: software systems and formal libraries; mathematicians only through their recorded selections (Gangloff2026); undergraduates and school pupils as raters of problems (Mishra2025); bears on H7, H11, H8, H18; sources Johansson2011, Claessen2013, Johansson2014, Johansson2021, Colton1999, Colton2000, Tsoukalas2025, Gangloff2026, Patel2026, Mishra2025]`

#### E10. A discovery program's record with mathematicians belongs to its rule and to the people who chose what to announce

**Found.** Graffiti's conjectures "have inspired about eighty papers" (DeLaViña, a collaborator; her own bibliography). Its author evaluated conjectures, fed counterexamples back and re-ran the program, and "after a few rounds … announced some". He said why he announced few: "I can't estimate their value and I do not want to communicate too many true but trivial conjectures." In a re-run of the 1980s rules, DeLaViña judged 6 of 23 accepted conjectures interesting; from 92 left pending after she removed the known and trivial, the author marked 5 within thirty minutes. Conjectures 1 to 746 came from the 1980s version, before the later rule that keeps a conjecture only if some stored example shows it is not implied by those already held. TxGraffiti's authors describe "a small selection" of results its conjectures stimulated, "selected from among hundreds … for … structural appeal, empirical sharpness, and resistance to proof", and say mathematicians shaped "the very criteria" by which it judges relevance; its author co-wrote every paper they list. AM's rediscoveries leaned on its user ("the very best examples of AM in action were brought to full fruition only by a human developer") and on its representation ("the density of worthwhile math concepts as represented in Lisp"); 33 of its 43 heuristics of interest pass on interest "derived elsewhere", so a user's interest steers the theory (Lenat and Brown 1983; Colton and others 2000). The critique of AM by Ritchie and Hanna (1984) could not be obtained.

**Bears on.** H8 ("who or what produced a proof does not matter"), H7, H11.

**Means for Archē.** No study separates a program's rule from its users' selection; in every record read the selection was large. Machine-made conjectures, definitions or proofs entering the library would need a person's veto, or a plain statement that they had none `[our own inference]`.

**Confidence.** Medium: participants' histories, not measurements; no denominators exist.

`[expert testimony (participants' accounts) and observation (one documented demonstration); mathematicians (the programs' authors and collaborators); bears on H8, H7, H11; sources DeLaVina, Davila2024, Davila2025, LenatBrown1983, Colton2000]`

#### E11. The programs write down moves for making definitions and conjectures, and two rules for admitting new items; none has been checked against how mathematicians work

**Found.** The programs' production rules and filters are an explicit list of moves: specialise, generalise, compose, negate, quantify, match variables, count; state a conjecture for the largest class where it holds (Graffiti's "echo" rule drops one that "can be generalized to a larger class"); test against stored examples; strengthen until a stored example is sharp (Colton and others 2000; DeLaViña). Two admission rules are stated. Graffiti's later rule keeps a conjecture only if a stored example shows it says something the held ones do not, and stores the conjectures it supersedes "separately in the case the new conjecture will be refuted" (also kept in TxGraffiti). The theory-exploration tools drop what follows by routine reasoning from what is held. Discovery programs also keep statuses between true and false: "true on the examples held, unproved" apart from "theorem" ("we reserve 'theorem' exclusively for statements established by a formal proof", Davila 2024), and "disproved" with its counterexample. One learner study used such a program: five undergraduate volunteers proved or refuted machine conjectures about graph invariants and constructed counterexamples, which the program used to make a harder conjecture; at lower levels "a randomly generated conjecture may be too difficult", so a teacher chose the invariants; the self-reported gain in understanding averaged 3.4 of 5 (Brankovic, Muir, Giggins, 2014). A learned system whose criterion is "challenging for the current agent but still provable" found harder conjectures mostly "by making the statements longer and more complicated" (Poesia and others, 2024).

**Bears on.** H7, H8, H18, H13; Q122, Q129.

**Means for Archē.** H7's "ways of making definitions and conjectures" have a written catalogue to start from, with the standing "what discovery programs do", not "what mathematicians do". Graffiti's rule becomes a candidate answer to Q122: admit a further proof only if it is strictly better for at least one reference start, and keep displaced proofs restorable; the explorers' rule needs Q12's test of sameness. The statuses answer part of Q129. A loop of machine conjecture, learner proof or counterexample, and harder conjecture is one ready-made practice form for H18, though it trains testing conjectures more than making them, and its difficulty must be controlled `[our own inference]`.

**Confidence.** Low as evidence about learning (one study, five students, self-report, no control); high that the catalogues and rules exist as described.

`[observation of software systems; expert testimony; one observation of undergraduates (n = 5, self-report); bears on H7, H8, H18, H13; sources Colton2000, DeLaVina, Davila2024, Johansson2014, Brankovic2014, Poesia2024]`
