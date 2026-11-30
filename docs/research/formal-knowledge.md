<!-- STATE
Milestone: full draft, before the attack (30 November 2026, about 22:00 UTC). Session started 19:42 UTC.
Done: plan; sweep in two batches of three (workflow runs wf_e6158021-681 and wf_3338b7d2-504); follow-ups (wf_4b27ff07-2ab: F1 computed check against the undergraduate list, F2 repository checks, C1 completeness critic, QM question mapping); one count of Metamath's library run inline; this draft.
Next: attack by about five agents who did not write the draft; answer every objection in section 8 and correct the body; one agent checks that corrections marked as made appear; word-count the summary; final commit "Field E report: complete".
Scratch notes and downloaded sources live outside the repository and do not survive the machine; only what is in this file does.
-->

# Field E report

## Summary for the owner

**What was done.** Ten agents surveyed formal and structured mathematical knowledge and read about 120 sources, most in part; one computed a check no source had published. Nothing here studied learners of the fixed audience; almost everything studied texts and software.

**Findings, what each means, and confidence.**

1. **"Checked against Lean" is several claims, and none of them is "the sentence says what the formal statement says"** (E4, E18, E19; H10, P4; Q99). Released benchmark statements were unfaithful to their source at rates from 14% to about 40%; model judges err both ways; one benchmark paid $6.89 a statement for expert checking. *Means:* P4 needs separate states for "formalised", "proved" and "the text matches", and the last needs its own check. *Confidence:* high on direction.
2. **Mathlib keeps one proof per result and renames hundreds of declarations a month** (E1, E3; P8, H10, Q11). Metamath's library, by contrast, keeps 533 alternative proofs and 2,882 dated notes of proofs shortened. *Means:* P8's premise holds for Mathlib, not for all libraries; Archē needs its own permanent identifiers. *Confidence:* high.
3. **The graph a proof assistant records is not a map of prerequisites** (E7; H10, H15). Three quarters of Mathlib's edges are inserted by the system. *Confidence:* high.
4. **Network importance picks out central definitions, not the theorems a syllabus names** (E8, E9; H11, Q48). Our own computation on Mathlib: used-by counts rank the undergraduate list's definitions at AUROC 0.86 and its theorems at 0.65; 18% of its theorems are used by nothing. One preprint finds the same split. *Means:* H11 holds for definitions and goes against for theorems as worded; a canon needs outside input. *Confidence:* medium.
5. **People agree only moderately on prerequisites and see them run both ways** (E10; H15, Q111, Q125). *Confidence:* medium.
6. **H5's per-proof prerequisites are a known and/or structure** (E22; Q111, P7). Learning spaces give a checkable rule against circular holdings; the cheapest route counting shared prerequisites once is hard to compute. *Confidence:* high on the mathematics, untested on learners.
7. **Working databases hold records H4 lacks** (E16; H4, P5, Q133, Q157): the value of a property for an object, relations between properties, maps. *Confidence:* high.
8. **Lasting identifiers are opaque, with changeable labels; no system splits one** (E14, E15; Q11, Q01). No source offers a test of "the same statement". *Confidence:* high.
9. **No computed criterion of interest has been checked against mathematicians for definitions or conjectures; discovery programs' records rest on human selection** (E11, E12; H7, H8). *Confidence:* high on the absence.

**What stays unknown.** Whether any structure other than a graph helps people learn mathematics; the error rate of prose written against an existing formal statement; whether learners gain from routes ordered by any network measure.

**Ideas not considered before.** Review records keyed to a fingerprint of the formal statement, so a library update re-opens only reviews whose meaning changed. A wrong or merged unit keeps its identifier as a signpost. Importance by kind of unit. Learning-space axioms as the validator's rule. A consistency check of property records without Lean. Dated "proof shortened" notes as H8's record. P7 must say whether shared prerequisites count once.

## Contents

1. What this report is, and how to read it
2. Findings E1 to E22
3. Structures other than a graph: candidates for the second wave
4. The case study's questions
5. What the evidence says about each hypothesis
6. What was left out, and follow-ups
7. Sources and how each was read
8. Objections and answers
9. How this report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field E is formal and structured mathematical knowledge: proof assistants and their libraries, databases of mathematics, and structures other than a graph. This report surveys the field for what could change Archē's fundamental approach. It maps the structures other than a graph and names those the second wave should assess; it does not assess them. Per the ticket it also covers network analyses of formal libraries (importance and prerequisites), programs that make definitions and conjectures, work identity, and the classification of mathematics.

### 1.2 Labels

H1 to H27 are the hypotheses of the vision statement. P1 to P9 are its nine unruled proposals, numbered as in the first case study (its section 1.2): P1 no points or streaks; P2 the profile drawn from ordinary work; P3 AI spent when a unit is made; P4 three visible content states; P5 a unit is one thing of exactly one kind; P6 every connection carries a checkable reason, and "no connection is known" can be said; P7 estimated hours choose routes; P8 alternative formalised proofs live in Archē's own Lean project; P9 gaps on learners' routes set the build order. Q01 to Q165 are the case study's questions; 62 are routed to field E. E1 to E22 are this report's findings.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence (controlled study, observation, expert testimony, our own inference), who was studied, the hypotheses, and the sources. Most of this field studies texts and software. Such evidence is labelled "observation; other: a formal library, no people studied" or similar. Where people were studied, the population is named exactly. No source studied the fixed audience (adults who study proof-based mathematics for years for its own sake). "Our own inference" marks what this report concludes and no source states. "Our count" and "our computation" mark figures this session computed from downloaded files; section 9 gives the method.

### 1.4 How sources were read

Each source carries one of: read in full (the whole text was downloaded and read); read in part (sections named in section 7); abstract only; search snippet only; summary only (fetch tool); recalled, not opened. No label was upgraded. No fetch tool that summarises was used: every source marked read was downloaded and its text extracted.

## 2. Findings

### A. Formal libraries as a source and as a check

#### E1. Mathlib keeps one proof of each result; Metamath's library keeps alternatives and records every shortening

**Found.** Mathlib's maintainers describe it as "a library of theorems with verification that they are true, and not as a library of proofs" (Wieser, 2025, in the community forum). When a better proof arrives the old one is removed; a second proof goes into the separate Archive folder only "very very rare[ly]" (Rothgang, 2026). A different proof enters only as a differently generalised statement, or as the general theory it builds, without the proof itself (Carneiro 2021; Rothgang 2026). After quadratic reciprocity was reproved, "the old proof was completely removed", though "the ingredients of the combinatorial proof are still there" (2025). No written policy page was found; this is the maintainers' stated practice. At the pinned commit the Archive holds 87 files; one theorem met by chance (the sum of prime reciprocals diverges) is formalised there and in the main library, both times by Erdős's proof, in two statement forms. Where Mathlib's index of 100 famous theorems points to several independent Lean proofs of one theorem, they sit in separate outside repositories. Mathlib also accepts contributions only at "very high standards", and its maintainers "will summarily close without comment any low quality PR produced using LLMs" without expert supervision; over 2,600 pull requests were open in mid-2026.

Metamath's main library, set.mm, does the opposite (our count at commit f4a03f6, 30 November 2026). Of 48,532 proved statements, 533 have labels containing "ALT", most of them alternative proofs of a statement proved elsewhere in the file ("Alternate proof of ~ id … for demonstration purposes"); 2,882 comments record "Proof shortened by" a named contributor with a date, from 1999 to 2026 and over 100 in every year since 2011 except 2017 (25); 1,932 statements carry "Proof modification is discouraged". Mizar's revision tools remove duplicate equivalent theorems (Bancerek and others, 2018). Whether the Isabelle Archive of Formal Proofs keeps several proofs was not checked.

**Bears on.** P8 (supports its premise for Mathlib; against it for "the upstream libraries" in general), H5, H8, H10; Q102, Q122.

**Means for Archē.** Mathlib cannot be the home of H5's many proofs, and an anchor tied to an upstream proof can lose that proof without notice. Alternative proofs need a home Archē controls (P8), unless the formal side is not Lean alone. Metamath shows a library at scale that keeps alternative proofs beside the main one and dates every shortening, which is the record H8's "the library keeps finding new proofs and simplifying old ones" would need `[our own inference]`. Contributing to Mathlib is open only to work an expert can defend (H10).

**Confidence.** High for both libraries' practice; Metamath's counts are lower bounds by text pattern, and not every "ALT" label is a second proof of the same statement.

`[expert testimony (maintainers, forum archives 2021–2026; contribution page); observation (our counts in two libraries); other: formal libraries, no people studied; bears on P8, H5, H8, H10; sources ZulipDiffProofs, ZulipRedundancy, ZulipFormalizingDiff, ZulipAltProofs, MathlibContribute, MathlibPin, Freek100, Metamath_setmm, Bancerek2018]`

#### E2. The formal libraries fix defaults that are not the taught ones, generalised for a library, not a learner

**Found.** At the pinned commit, Mathlib defines a compact set by filters; separation is left out of compactness ("sometimes included … especially in the French literature, but we do not include it here"); the product of two spaces carries the coarsest topology making both projections continuous, and n factors are functions on an index type. The cover form is one theorem, `isCompact_iff_finite_subcover`, whose covers are indexed by a type in the same universe as the space, a restriction no learner sees; `IsCompact.prod` is proved by ultrafilters. Mathlib "intentionally has very high standards (on generality …)" and, "if it breaks a tie, … uses the proof which holds in greater generality". A linter flags hypotheses a proof does not use, to catch "free" generalisations (Baanen and others, 2025). The Mizar developers warn that dropping assumptions automatically "could be dangerous": a generalised "odd" made π odd, "as it is not even" (Bancerek and others, 2018). Tau Ceti, the second formal library H11 names, describes itself as "implemented and maintained by AI contributors, subject to adversarial review"; it "always defers to design decisions made in Mathlib", "won't push material upstream", says "AI formalized definitions are, a priori, untrustworthy", aims at what "graduate students at a subject-specific conference" would know, and "is not trying to improve the state of the art for curation, clarity, and understanding: those are explicitly human activities".

**Bears on.** H11 (its formal fallback is not neutral), H10, H15; Q103, Q104, Q115, Q131, Q150, Q152.

**Means for Archē.** The case study's F9 is confirmed and extended: the formal half of H11's fallback brings Mathlib's choices by default, at greater generality than is taught, and Tau Ceti disclaims the curation Archē's aim needs. A taught statement anchored upstream will often be a special case of its anchor, which favours a restatement in Archē's own project (Q131, option b). Stating a lemma with exactly the hypotheses its proof uses (Q152, option a) has tool support but needs a human check against absurd generalisations `[our own inference]`.

**Confidence.** High for what the sources say and the pinned library holds.

`[observation of the pinned library and of project documents; expert testimony (maintainers' and developers' descriptions); other: formal libraries, no people studied; bears on H11, H10, H15; sources MathlibPin, MathlibContribute, ZulipDiffProofs, Baanen2025, Bancerek2018, TauCeti2026]`

#### E3. A formal library's names are not permanent identifiers; Mathlib's change by hundreds a month

**Found.** Mathlib's style guide allows deprecated names to be "deleted after 6 months", and allows, while discouraging, renaming X to Y and W to X in one change, in which case "no deprecation attribute is required for X": an old name can come to denote another statement. At the pinned commit (22 November 2026) we counted 6,141 live deprecation markers, all but two dated from May 2026 on: between 435 and 1,430 a month, against roughly 262,000 declarations by a rough count. The count both over- and under-states change: paired additive and multiplicative names inflate it, a deprecation is not always a rename, and a statement changed under an unchanged name leaves no marker. Mathematical Components keeps deprecations "for at least one release" and tries to keep them "at least two years". The Isabelle Archive of Formal Proofs freezes released entries to the stable Isabelle release, archives every old version, and sends "major non-monotone changes" to a new entry. Across four Isabelle versions and over 21,000 of its theories, half of 12,079 compatibility issues were references to facts that no longer existed, and renamed or moved components were the commonest root cause in a sample of 418 (Luan and others, 2025). The Mizar library has "no absolute names" for its items. Mathlib links declarations to outside identifiers meant to be permanent: at the pin, about 590 Stacks-project references, under 20 to Kerodon and about 170 to Wikidata (counts by two patterns differ by a few); one Stacks reference names which of two proofs is followed. A 2026 preprint stores each human decision about a formal statement with a fingerprint of the statement "as Lean elaborated it" and of the definitions it depends on; over 229 pairs of Mathlib revisions it kept 12,780 of 12,898 such records and re-opened the rest, where text comparison missed at least 38 of 118 changes or re-opened at least 13 times as many (Che and others, 2026; synthetic records on a stratified sample).

**Bears on.** H10, P4; Q11, Q107, Q135, Q164.

**Means for Archē.** An anchor is a name in a library that retires hundreds of names a month and may reuse one. Archē's identifiers must be its own, and every anchor needs a check of meaning, not only of existence, at each update. A "reviewed" state can be tied to a fingerprint of the elaborated statement, so that an update re-opens only the reviews whose meaning changed. AFP's model, a frozen release with development behind it, is one answer to Q107 `[our own inference]`.

**Confidence.** High for the policies; medium for the rate (one commit, a lexical count, neither bound established); the fingerprint result is one unreviewed preprint.

`[observation (our count at the pinned commit; an empirical study of AFP; one preprint's evaluation) and expert testimony (written policies); other: formal libraries, no people studied; bears on H10, P4; sources MathlibStyle, MathlibPin, MathComp, AFP, Luan2025, Bancerek2018, ProofPatch2026]`

#### E4. "Checked against Lean" splits into states per statement and per proof, local and transitive; states set by hand drift; the standard tool holds one proof per statement

**Found.** A Lean blueprint (leanblueprint, Massot), the format of large formalisation projects, ties each informal statement and each informal proof to Lean names. `\uses` lists labels "necessary to state the definition/theorem or only in the proof"; `\leanok` claims an environment "fully formalized", where an environment "could be either a definition/statement or a proof". Its graph shows eight states (stated, can state, not ready, proved, can prove, defined, fully proved, in Mathlib). Its checker confirms only that the Lean names exist. In the polynomial Freiman–Ruzsa project a proof was "locally complete" while a lemma it rested on was not, and formalising found a hypothesis ("non-empty") the informal statement had left out; "Blueprint does not automatically verify the proof … so we have to manually update the blueprint" (Tao, 2023). When five projects' blueprints were regenerated from their Lean code, the hand-kept data had drifted: unused nodes, missing edges, states kept on statements but not proofs, results upstream not marked, and one statement "semantically incorrect, as its AI-generated proof did not depend on surrounding lemmas"; nodes that exist only in prose "must still be managed manually" (Zhu, Monticone, Avigad, Welleck, 2026). The tool's code holds one proof per statement: a second proof overwrites the first (the last in document order wins), its `\uses` are dropped, and "can prove" is an AND over the statement's uses and that one proof's uses; no cycle check was found (our reading of plastexdepgraph and leanblueprint source).

**Bears on.** P4, P6, H15, H10, H5; Q101, Q111, Q125, Q153; case-study F1.

**Means for Archē.** P4's single "machine-checked" state is too coarse. Practice already distinguishes a statement formalised from one proved, a proof complete locally from one complete down to the axioms, and "needed to state" from "needed to prove", which is H15's split and the case study's F4. A human "to read this you must know" list can be compared with its formal proof's dependencies where one exists; the comparison catches missing and dead entries. For prose with no formal counterpart it offers nothing. The standard tool cannot hold H5's alternative proofs, so Archē's structure for them would be new `[our own inference]`.

**Confidence.** High for what the formats and code do; medium for the drift (case reports by a tool's authors, no counts).

`[observation (tool documentation and source code; case reports) and expert testimony (a project lead); other: formalisation projects and their mathematicians, no learners; bears on P4, P6, H15, H10, H5; sources LeanBlueprint, plastexdepgraph, Tao2023PFR, Zhu2026]`

#### E5. Formal libraries hold a false statement as a theorem of its negation, an open problem and a known but unformalised result under one marker, and independence only in prose

**Found** (our observation of code and data). Mathlib's separate Counterexamples library (31 files at the pin) states refutations four ways: as a named theorem of the negated general claim (`product_of_normal_not_normal : ¬ ∀ … NormalSpace X → NormalSpace Y → NormalSpace (X × Y)`, docstring "The product of two normal spaces need not be normal", exactly one of the case study's tempting false statements); as a negated property of one named object (`not_normalSpace_prod : ¬NormalSpace (ℝₗ × ℝₗ)` for the Sorgenfrey plane); as a named conjecture with theorems refuting cases (Euler's sum of powers); or as an existence statement. One file names a well-known counterexample and proves only half of it, with the unproved half in a docstring and a "TODO". Mathlib's `Wanted` library holds 31 statements without proofs under one marker, `proof_wanted`; these include known results not yet formalised (the Poincaré conjecture in several forms) and one open problem (Conway's 99-graph problem); only the prose tells them apart. The independence of the continuum hypothesis is linked from Mathlib's list of 100 theorems to an outside project. π-Base stores 834 traits with value false and 1,312 with value true; it stores no false implication, but computes counterexamples to the converse of each stored theorem and shows "cannot be proven from other theorems or disproven from a counterexample" when neither holds. A converse "independent of ZFC" is noted only in prose; a field "additional_axioms: CH" is drafted and commented out. Formal Conjectures marks each statement as research open, research solved, textbook, test or support, and plans a vote on "True, False, or independent of ZFC".

**Bears on.** H4, P5, P4, H9; Q07, Q43, Q129.

**Means for Archē.** A tempting false statement has three working forms: a theorem of its negation, named after the claim (formal libraries); a computed row in a table of properties (π-Base); a statement with a status and a witness (discovery programs, E13). None is "a statement unit with truth value false". The case study's "refuted claim" kind has precedents; "open", "known but not yet in the library" and "independent of the ambient axioms" are not told apart by any library read, and will need their own statuses if Archē wants them (Q129) `[our own inference]`.

**Confidence.** High (observation of code and data at stated commits).

`[observation (our reading and counts of code and data); other: formal libraries and a database, no people studied; bears on H4, P5, P4, H9; sources MathlibCounterexamples, MathlibWanted, MathlibDocsLists, piBaseData, piBaseWeb, FormalConj2026]`

#### E6. A library records which axioms a proof uses, as one coarse bit; a technique with an exact form is held as a theorem with a use pattern, and named only in prose

**Found** (our observation of code). Lean computes, for every declaration, the axioms it depends on transitively, and stores them with the compiled library; Mathlib uses this to reject unfinished proofs and in tests ("'test_axioms' depends on axioms: [propext]"). Mathlib's own note says "we use the law of excluded middle (LEM) and the axiom of choice (AC) freely" and that one can "check if a lemma uses the axiom of choice by using `#print axioms`". The record names axioms, not principles: excluded middle shows only as the axiom of choice (from which Lean derives it, recalled), and Zorn's lemma or the ultrafilter lemma are ordinary theorems that do not appear. The technique of the case study's tube-lemma proof is a theorem, `IsCompact.induction_on`, marked for use as an elimination principle, whose four hypotheses are the technique's slots (empty set, monotone, union, local) and whose property is chosen at each use; we found at least 16 uses, a copy for Lindelöf sets, and a new principle in algebraic geometry built on another. Our lexical counts over Mathlib: 522 attribute lists marking theorems for such use, 544 declarations with "induction" in the name. Techniques are named only in prose: a pigeonhole module gathers about 25 formulations under the stated axes on which they vary ("'pigeonhole principle' is mentioned in the docstrings instead of the names"); "Zorn" appears on 131 lines; none of Mathlib's 38 library notes names a mathematical technique. Mathlib's `#explode` command lays out a proof term as a numbered table in which each line lists the lines it depends on.

**Bears on.** H3, H4, P5; Q09, Q151, Q19, Q20, Q75, Q162.

**Means for Archē.** "A technique stored as a theorem with a use pattern", one of the case study's ideas, is how the formal library already holds techniques with an exact form; the slots are the theorem's hypotheses, and where else a technique appears can be listed from its uses, for techniques that are formalised. Techniques without an exact form have no formal home. Which logical principles a proof uses (Q09) can be shown per proof only as "uses choice or excluded middle"; a finer record needs a walk over the named theorems a proof uses. That record cannot tell whether a translation through complements "adds nothing" (Q151) `[our own inference]`.

**Confidence.** High for the code; the counts are lexical and the axiom spread was not run (Mathlib was not built).

`[observation of code and library notes (our counts); other: a formal library and its language, no people studied; bears on H3, H4, P5; sources LeanCollectAxioms, MathlibLogicBasic, MathlibAxiomTests, MathlibCompact, MathlibPigeonhole, MathlibExplode]`

### B. Networks, importance and prerequisites

#### E7. The dependency graph a proof assistant records is not a map of prerequisites

**Found.** In Mathlib's full compiler graph at one commit of February 2026, 74.2% of dependency edges "are invisible in the source code": the elaborator, the part of Lean that fills in what an author leaves implicit, inserted them. Edges split 8.1% from statements only, 43.9% from proofs only and 48.0% both. The most-cited declarations are language machinery (`OfNat.ofNat`, in-degree 89,936; `Eq.refl`, 69,580), and the Chinese Remainder Theorem is not in the top 100. In-degree, PageRank and betweenness, three measures of a node's centrality, give top-ten lists with "almost no overlap". The authors propose the edges not inserted by type-class search as "a closer proxy for human-intended dependencies", but do not test it, and their two-way split has no class for references that tactics insert (Li, Peng, Severini, Shafto, 2026). Mathlib's folders and namespaces agree with each other (a normalised mutual information of 0.71, where 1 is identical) but not with communities found in the dependency graph (0.34). Lean users say: "the logical dependency order is not necessarily the pedagogical dependency order. We do not learn real numbers after Cauchy sequences, quite the reverse!"; Mathlib "does single variable calculus after multivariable calculus" (community forum, 2023). Formal practice separates several meanings of "dependency" and can compute a minimal set by removing an item and re-checking (Alama, Mamane, Urban, 2012).

**Bears on.** H10, H15, H11, H5, H4, P6; Q15, Q110, Q111, Q125.

**Means for Archē.** Lean dependencies cannot stand in for prerequisites: they overshoot, follow the library's general-first order, and, with one proof per result, cannot show alternative proofs. Two narrower uses survive. A formal proof's dependencies can check a human list (E4). And for a proof in Archē's own project, "P does not use X" has a certificate: P still checks with X removed, relative to a chosen meaning of "use" (Q15) `[our own inference]`.

**Confidence.** High that the raw graph is not a prerequisite map. The network figures rest on one preprint, produced with AI assistance and internally inconsistent in places (two node counts, two lengths of its longest chain, two "most-cited" declarations).

`[observation; other: a formal library at one commit, no people studied; expert testimony (forum, informal); bears on H10, H15, H11, P6; sources Li2026, ZulipDepGraph, Alama2012]`

#### E8. One preprint checked network measures against what people singled out: use counts were weak for theorems, strong for definitions, and the chain of results beneath a theorem did better

**Found.** One single-author preprint (Gangloff, November 2026) asks which Mathlib theorems are singled out: those Mathlib's module documentation marks as main results (a choice of its formalisers); those linked from four curated lists pooled together (Wiedijk's 100 theorems, the 1,000+ list, an overview by area, and an undergraduate syllabus); those given a name; and, in a second data set, the results authors of 20,144 arXiv papers state in their introductions. Within each subfield it measures how well a score ranks the singled-out theorems above the rest (AUROC: 0.5 is chance, 1 perfect). On the pooled lists, measures of later use (number of hand-written users; PageRank on the use graph) reach 0.630; the height of the chain of uses beneath a theorem, also a graph measure, 0.715, the joint best single feature (it correlates at 0.96 with the size of the fully unfolded proof); a weighted profile of features computable when the result is proved, 0.833. Adding the use measures to that profile changes it by −0.001 to +0.003. A language-model judge leads on the curated lists, the undergraduate syllabus included; the author's explanation is that "what it knows is the canon, the results that are taught, surveyed and listed as landmarks". For definitions the picture reverses: features of a definition when written reach 0.609 against the 2,735 definitions documented as main ones, use reaches 0.677, the judge 0.549; "theorems are thus valued for what they contain and definitions for what they enable". No figure is given for the undergraduate list alone, and the lists barely overlap. The other rankings found lack a human reference: the Mathlib network study checks centrality only against whether an author typed `theorem` rather than `lemma`; PageRank on HOL Light was judged by how often an automated prover succeeded (41.4% of problems with 128 premises, against 46.2% with 512 for the best direct measure); a ranking of 1.88 million theorems from arXiv papers, with edges extracted by a language model, reports no validation; and a study of the link networks of Wikipedia, MathWorld and the DLMF defined its "relevant" set from the very features it tested, "in the absence of" a group of experts.

**Bears on.** H11, H16, P3, P9; Q48, Q49.

**Means for Archē.** H11's "importance is derived from the network" has no validated form relative to a goal. Against recorded human selections, how much a theorem is used is weak evidence of importance; how deep it sits is better; for definitions, use is the best signal found. What curricula contain is partly a fact about the community (the canon) that no graph holds; a computed canon would need syllabi or a judge spent when the library is made (P3) `[our own inference]`. None of these measures was tested on learners.

**Confidence.** Medium: one unreviewed preprint, written with AI assistance, on one library version, with recorded selections as a proxy for importance. High that no other check against a human reference was found, apart from E9.

`[observation (retrospective analysis of recorded selections); other: Mathlib contributors' recorded selections; other: curated lists, one of them a national syllabus; mathematicians (authors of 20,144 arXiv papers); other: language-model judges; no learners; bears on H11, H16, P3, P9; sources Gangloff2026, Li2026, Kaliszyk2014, Berczi2025, Gonzaga2014]`

#### E9. Our computation: Mathlib's network ranks the undergraduate syllabus's definitions high and its theorems only a little above chance, and the syllabus is not closed under its own dependencies

**Found** (our computation; method in section 9). We joined the Mathlib declaration graph released with Li and others (2026; 308,129 declarations, 8,431,611 edges, Mathlib commit 534cf0b of 2 February 2026) with Mathlib's undergraduate list at the same commit. The list's header says its topics were "originally gathered from" the 2020 programme of a French competitive examination for teachers (the source is a French ministry document; that it is the *agrégation externe* is recalled, not opened). Of its 565 topic entries, 143 are empty (not yet formalised), 49 are web links, and the rest resolve to 345 distinct declarations: 111 theorems and 234 definitions, structures or abbreviations. It has no prerequisite edges, and no entry is named as a proof technique; neither the finite-product theorem nor Tychonoff's theorem is listed. Ranking each kind of declaration against the rest of its kind:

| Declarations | Measure | AUROC (95% interval) | Within top-level directory |
|---|---|---|---|
| Definition-like (234 listed, 52,070 others) | in-degree (number of users) | 0.864 (0.840–0.888) | 0.890 |
| Definition-like | PageRank, full graph | 0.817 | 0.869 |
| Theorems, generated lemmas removed (111 listed, 213,847 others) | in-degree | 0.653 (0.604–0.699) | 0.652 |
| Theorems | PageRank, full graph | 0.565 | 0.588 |
| Theorems | PageRank, edges not inserted automatically | 0.605 | 0.595 |

Two-thirds of the listed definitions are in the top 10% by in-degree; 2 of the 111 listed theorems are in the top 1%, and 20 of them (18%) are used by no other declaration (Arzelà–Ascoli among them). PageRank never beats plain in-degree, and neither does dropping the edges the system inserts. Over all kinds the AUROC is 0.834, but that mostly reflects that the list is two-thirds definitions while the library is four-fifths theorems. Of everything the listed items depend on, 0.63% is listed (the most possible is 1.04%); even among dependencies used by at least 1,000 declarations, only 5.6% are listed. By directory, listed theorems rank well in topology (0.78, 21 theorems) and at or below chance in the few-theorem directories of ring theory and probability.

**Bears on.** H11, H12, H16, P9; Q48, Q49.

**Means for Archē.** This answers the ticket's question directly. The used-by count is a good filter for the central concepts a syllabus names, and a poor one for the theorems it names: named theorems are often end results that nothing cites. H11's network-derived importance, as worded, goes against for theorems and holds for definitions. A syllabus is a list of topics, not a closed set: turning "the equivalent of an honours degree" into units (Q49) must add dependencies, which the list does not supply, and no list can supply techniques `[our own inference]`. Nothing here is relative to a learner's goal, and no learner was studied.

**Confidence.** Medium: one library, one commit, one list of one country's programme; the bootstrap intervals ignore the variance of the negatives; "explicit" edges are only as the data set flags them; Gangloff's dependency height was not computed.

`[observation (our computation); other: a formal library and a curated list, no people studied; bears on H11, H12, H16, P9; sources MathlibGraphData, MathlibYAML, Li2026, Gangloff2026]`

#### E10. Computed prerequisite edges reach about 70% agreement with human labels, but people agree with each other only moderately, often judge dependence to run both ways, and no such check exists for a formal library

**Found.** No study found compares a formal library's prerequisite edges, compiler-derived or written by hand, with a syllabus order, a textbook order or expert-annotated pairs. Large human-authored "uses" graphs exist (ProofWiki's links placed at the step that uses a fact; the Stacks project's references between tags) and were not examined here (section 6). The education literature compares computed edges with human labels between concepts the size of a Wikipedia article. On 658 mathematics concept pairs from one university's course pages, checked by two experts (75 of them prerequisites), a measure built from how two Wikipedia articles link to each other reached 73.9% accuracy and F1 71.9 (F1 balances precision and recall; 100 is perfect) (Liang and others, 2015). On calculus concepts from online courses, three annotators agreed with κ = 0.59 (agreement beyond chance; 1 is perfect), and the best classifier reached F1 71.1 against their labels (Pan and others, 2017). On statistics topics, judges' ratings correlated at only 0.36, and they "marked many pairs of concepts as being at least somewhat co-dependent" (Gordon and others, 2016), while the tools assume a strict order with no cycles (Liang and others, 2018).

**Bears on.** H15, P6, H17; Q111, Q125.

**Means for Archē.** A "correct" prerequisite list is not well defined even for introductory calculus: any check of computed or written edges against people has a noisy reference, near κ = 0.6. People see mutual dependence where the tools and formal libraries see a strict order, so the cycles the case study met among alternative proofs (Q111) are not an artefact of its design `[our own inference]`. None of this concerns theorems or proofs at university level.

**Confidence.** Medium for the figures (small data sets at school and introductory college level); high that no comparison for a formal library was found.

`[observation (algorithms scored against labels; annotator agreement); other: course pages and concept maps labelled by two domain experts, students of the subject, crowd workers and NLP graduate students; no learners studied; bears on H15, P6, H17; sources Liang2015, Pan2017, Gordon2016, Liang2018]`

### C. Programs that make definitions and conjectures

#### E11. Criteria of interest have been checked against what people singled out only weakly for theorems, and barely for definitions; no mathematician rated a machine's definitions or conjectures in any study found

**Found.** *Theorems.* Theory-exploration tools inside proof assistants were checked against the lemmas of Isabelle's libraries, taken as the benchmark of what is interesting: IsaCoSy reached recall 83% and 100% with precision 63% and 38%, on benchmarks of 12 and 9 theorems (Johansson, Dixon, Bundy, 2011); HipSpec, built on QuickSpec, precision 80% and 90%, recall 73% and 100%, its authors noting that the test "assumes that the Isabelle library is so well-designed that it contains exactly all interesting properties and nothing more" (Claessen and others, 2013). Their criteria are structural: generate only terms not reducible by what is known, keep what is "difficult to prove", drop what follows by routine reasoning. The one large check is E8's preprint: a profile of features fitted to recorded selections ranks them at about 0.78 to 0.83, no single feature does as well, and the newest single criterion, proof length over statement length (Patel and others, 2026, validated only against later use), reaches about 0.67 to 0.69. Among close variants of one theorem, the profile picks the one kept in 33% of groups, against 21% by chance, and the gain does not generalise. *Definitions.* The HR program re-invented 9 of 20 group-theory definitions its authors chose from one unnamed textbook, missing every subgroup notion; no precision was reported (Colton, Bundy, Walsh, 1999). A 2025 learned system was scored on how many of 180 items from a list built from one number-theory problem book (definitions and theorems mixed, some redundant) it rediscovered in a run: hand-set measures of interest did little better than random (random 4.68; novelty 4.50; parsimony 4.94; comprehensibility 8.23, on one starting theory), the best learned measure about 24 on another (Tsoukalas and others, 2025). E8's preprint finds nothing in a definition's form that predicts whether it is singled out. A 2000 survey of the measures says "it is not … in the scope of this paper to give psychological validation", and that "the true interestingness of results and definitions … may only come to light much later" (Colton, Bundy, Walsh, 2000).

**Bears on.** H7, H11, H8, H18; Q48, Q122.

**Means for Archē.** No computed criterion of worth for definitions or conjectures has been validated against mathematicians; for theorems, the only validation is retrospective and against library selections. A computed score that ranks definitions, conjectures or proofs in the library would be an untested hypothesis `[our own inference]`.

**Confidence.** High that no rating study by mathematicians was found (twelve searches); medium on the figures, mostly the systems' authors' own, on small benchmarks.

`[observation (software scored against human-made lists); other: software systems and formal libraries; mathematicians only through recorded selections (Gangloff2026); bears on H7, H11, H8, H18; sources Johansson2011, Claessen2013, Johansson2014, Johansson2021, Colton1999, Colton2000, Tsoukalas2025, Gangloff2026, Patel2026]`

#### E12. A discovery program's record with mathematicians belongs to its rule and to the people who chose what to announce

**Found.** Graffiti's conjectures "have inspired about eighty papers" (DeLaViña, a collaborator, from her own bibliography). Its author evaluated conjectures, fed counterexamples back and re-ran the program, and "after a few rounds … announced some". He said why he announced few: "I can't estimate their value and I do not want to communicate too many true but trivial conjectures." In a re-run of the 1980s rules, DeLaViña judged 6 of 23 accepted conjectures interesting; from 92 left after she removed the known and the trivial, the author marked 5 within thirty minutes. Conjectures 1 to 746 came from the 1980s version, before the later rule that keeps a conjecture only if a stored example shows it is not implied by those already held. TxGraffiti's authors report "a small selection" of results it stimulated, "selected from among hundreds … for … structural appeal, empirical sharpness, and resistance to proof", and say mathematicians shaped "the very criteria" by which it judges relevance; its author co-wrote every paper they list. AM's rediscoveries leaned on its user ("the very best examples of AM in action were brought to full fruition only by a human developer") and on its representation ("the density of worthwhile math concepts as represented in Lisp"); 33 of its 43 heuristics of interest pass on interest "derived elsewhere", so a user's interest steers the theory (Lenat and Brown 1983; Colton and others 2000). The critique of AM by Ritchie and Hanna (1984) could not be obtained.

**Bears on.** H8 ("who or what produced a proof does not matter"), H7, H11.

**Means for Archē.** No study separates a program's rule from its users' selection, and in every record read the selection was large. Machine-made conjectures, definitions or proofs entering the library would need a person's veto, or a plain statement that they had none `[our own inference]`.

**Confidence.** Medium: participants' histories, not measurements; no denominators exist.

`[expert testimony (participants' accounts) and observation (one documented demonstration); mathematicians (the programs' authors and collaborators); bears on H8, H7, H11; sources DeLaVina, Davila2024, Davila2025, LenatBrown1983, Colton2000]`

#### E13. The programs write down moves for making definitions and conjectures, two rules for admitting new items, and statuses between true and false; none has been checked against how mathematicians work

**Found.** The programs' production rules and filters are an explicit list of moves: specialise, generalise, compose, negate, quantify, match variables, count; state a conjecture for the largest class where it holds (Graffiti's "echo" rule drops one that "can be generalized to a larger class"); test against stored examples; strengthen until a stored example is sharp (Colton and others 2000; DeLaViña). Two admission rules are stated. Graffiti's later rule keeps a conjecture only if a stored example shows it says something the held ones do not, and stores the conjectures it supersedes "separately in the case the new conjecture will be refuted" (kept in TxGraffiti). The theory-exploration tools drop what follows by routine reasoning from what is held. The programs keep statuses between true and false: "true on the examples held, unproved" apart from "theorem" ("we reserve 'theorem' exclusively for statements established by a formal proof", Davila 2024), and "disproved" with its counterexample. One learner study used such a program: five undergraduate volunteers proved or refuted machine conjectures about graph invariants, and each counterexample they built led the program to a harder conjecture; at lower levels "a randomly generated conjecture may be too difficult", so a teacher chose the invariants; the self-reported gain in understanding averaged 3.4 of 5 (Brankovic, Muir, Giggins, 2014). A learned system whose criterion is "challenging for the current agent but still provable" found harder conjectures mostly "by making the statements longer and more complicated" (Poesia and others, 2024).

**Bears on.** H7, H8, H18, H13; Q122, Q129.

**Means for Archē.** H7's "ways of making definitions and conjectures" have a written catalogue to start from, with the standing "what discovery programs do", not "what mathematicians do". Graffiti's rule becomes a candidate answer to Q122: admit a further proof only if it is strictly better for at least one reference start, and keep displaced proofs restorable; the explorers' rule needs Q12's test of sameness. A loop of machine conjecture, learner proof or counterexample, and harder conjecture is one ready-made practice form for H18, though it trains testing conjectures more than making them, and its difficulty must be controlled `[our own inference]`.

**Confidence.** Low as evidence about learning (one study, five students, self-report, no control); high that the catalogues and rules exist as described.

`[observation of software systems; expert testimony; one observation of undergraduates (n = 5, computer science and engineering, self-report); bears on H7, H8, H18, H13; sources Colton2000, DeLaVina, Davila2024, Johansson2014, Brankovic2014, Poesia2024]`

### D. Databases of mathematics, classification and identity

#### E14. Identifiers that have lasted are opaque and registered, with a changeable label; a wrong or merged item keeps its identifier as a signpost; no system read has a rule for splitting one

**Found.** The Stacks project gives each result a four-character tag that "will always point to the same mathematical result", wherever the result moves; a separate file maps tags to readable labels, and only that file changes. A removed result keeps its tag "and there will be an explanation for its disappearance". In the tags file (our count, 30 November 2026) 21,446 tags are live and 67 are commented out with reasons such as "Taken out as an exact duplicate of 00CR", "Result was wrong", "now subsumed in 03MM"; one item changed kind (a remark became a lemma) and kept its tag. The OEIS keeps every A-number: of 402,199 sequences, 1,973 carry the keyword "dead", "an erroneous or duplicated sequence … with pointers to the correct versions"; since 2010 every submission and update is refereed by volunteer editors (Sloane 2018). The DLMF inserts added equations under interpolated numbers such as (4.13.3_1) and publishes each correction with the original text and the date reported. The LMFDB derives labels from mathematical invariants where it can, as "a permanent identifier", but needs arbitrary fallback codes, and one data set (the elliptic curves) had to be relabelled when two teams' data were joined. π-Base, Wikidata and the MaRDI knowledge graph likewise use registered opaque numbers with editable names. No source read states a rule for splitting an identifier, and none says how a reader's or learner's records follow a change.

**Bears on.** H10, P4, P5; Q11, Q135; with E3.

**Means for Archē.** The working answer to Q11 is an opaque permanent identifier with a changeable label (Q11's option b), not frozen readable names; Stacks has run it for over fifteen years. Retirement, merging and change of kind have precedents; splitting does not, and it is the case the case study met (a unit splits when one direction is first cited alone). A wrong or superseded unit should keep its identifier and point to its successor; this suits a library where false versions circulate in textbooks `[our own inference]`.

**Confidence.** High for the practices; the counts of retired items are not error rates (errors fixed in place leave no trace).

`[observation of documents and identifier files (our counts) and the projects' own accounts; other: reference works and databases, no people studied; bears on H10, P4, P5; sources StacksTags, StacksTagsFile, OEISkeywords, Sloane2018, DLMFerrata, Combes2024, LMFDB2015, Schubotz2023]`

#### E15. Identity of a result across sources is many-to-one and partial, and no source offers a test of "the same statement"

**Found.** At the pinned commit, Mathlib carries about 590 Stacks references to about 400 distinct tags; 127 tags are cited by more than one declaration, and 242 references carry a qualifier, which in a sample of 12 named a part ("second part", "(1) → (2)") in 11 and a generalisation in one (our count and sample). One name covers several statements: three Mathlib declarations are each documented as "the Heine–Borel theorem" (a closed bounded set in a proper space is compact; the closure of a bounded set is compact; a set is compact if and only if closed and bounded), and only the third carries the Wikidata identifier of "Heine–Borel theorem", an item that also links the Encyclopedia of Mathematics under "Borel-Lebesgue covering theorem" and ProofWiki (their statements were not opened). Wikidata lists 3,286 items typed as theorems, 115 with a Mathlib declaration (our query). The library world's standard for "the same work" (the IFLA Library Reference Model of 2017, read only as quoted on slides) defines a work as "the intellectual or artistic content of a distinct creation" and leaves its boundary to what "we define to be expressions of the same work": a convention applied by cataloguers. No application of it to theorems was found. A proposal for "fingerprint databases for theorems" indexes results by small canonical data, as the OEIS does by sequences, accepts false positives but "should never return a false negative", and notes that most objects lack such a fingerprint (Billey and Tenner 2013). Search engines for Mathlib count a result "the same or stronger" than the query as an exact match. A formal ontology of proof identity exists (Bianchetti and Venturi 2023) and was read as an abstract only; field D should take it.

**Bears on.** Q01 (blocking), Q03, Q50, H9, H11, P5, P6.

**Means for Archē.** Q01 has no ready test in field E. Practice holds one result with several forms (Q01's option b, the Library Reference Model's shape: a work with several expressions) and links sources by relations weaker than sameness: "part of", "one direction of", "generalises", "same or stronger". Archē will need these as connection types. A learner's target pinned by name pins a family of statements (Q50). A search for duplicates before a unit is written can tolerate false alarms checked by a person, but must not miss a duplicate `[our own inference]`.

**Confidence.** High for the counts and the absence of a test; the reference model was read at second hand.

`[observation (our counts and queries); expert testimony (a standard; an opinion piece); other: a formal library, a knowledge graph, databases, no people studied; bears on H9, H11, P5, P6; sources MathlibPin, WikidataQuery, SLRLN2018, Billey2013, Gao2024, Lu2025, Bianchetti2023]`

#### E16. Working databases of mathematics hold kinds of record that H4's four kinds lack, and one checks itself without a proof assistant

**Found.** π-Base (general topology; at 28 November 2026, 227 spaces, 251 properties, 948 theorems and 2,146 asserted traits, our count) stores a *trait*, the value of one property for one space, as its own record with references and a prose reason, and a theorem as an implication "AND(list of props) => prop". Its contributor guide refuses a trait or theorem the stored theorems already imply. On every change the build deduces all traits again and fails on any contradiction, unknown reference or duplicate name; it does not check proofs. Constructions are not data: "π-Base does not support *meta-properties*" such as "preserved by products", which are kept as standard English sentences on 199 of 251 property pages. Contributions must cite the literature or a question answered on Math.StackExchange or MathOverflow; "submissions that are the unedited output of an AI tool will be closed without review". Rival conventions are named on the record: compact says "Some authors call this property 'quasi-compact', and use 'compact' to mean quasi-compact and" Hausdorff; 120 of 251 properties carry aliases. Groupprops and Topospaces, wikis by one family of authors (Groupprops is on H11's list), hold one concept with several numbered equivalent definitions (8 for nilpotent group, 4 for compact space), each equivalence proved on its own page; they hold "this property survives that construction" as a typed relation with a yes or no and a link to its proof, and list where textbooks define the notion, with page numbers. FindStat stores maps between collections of combinatorial objects as data, so that a match can expose an equality nobody stated (Berg and others 2014).

**Bears on.** H4, P5, H9, H10, P4, P6; Q02, Q08, Q10, Q133, Q135, Q157.

**Means for Archē.** Three kinds of record recur that H4's statements, proofs, techniques and examples do not name: the value of a property for an object, with its reason (Q157's option d); a relation between properties or constructions, with its proof (Q133); a map between kinds of object. One concept with equal definitions, each tied to a proof of equivalence (Q02's option b), is working practice, as is naming a rival convention on the record (Q10). A library of property records can be checked mechanically for consistency at every change, a meaning of "machine-checked" that needs no Lean (Q101, Q135). An absent value reads as "not known", which is the form P6's "no connection is known" takes in such a table `[our own inference]`.

**Confidence.** High for what the databases hold and do; their accuracy and coverage were not checked (the case study found one false stored implication on Topospaces).

`[observation of data, code and contributor rules (our counts); other: databases and wikis, no people studied; bears on H4, P5, H9, H10, P4, P6; sources piBaseData, piBaseWeb, Groupprops, Topospaces, FindStat2014]`

#### E17. The classification of mathematics is far coarser than a unit, is revised by committee every ten years, and two expert services agree on about half of fine classes

**Found.** The Mathematics Subject Classification of 2020 has 63, 529 and 6,022 classes at its three levels; all of compactness is one class (54D30). It is revised every ten years after public comment (over 350 comments from more than 100 people for 2020), with "no changes at the two-digit level, but several at the three-digit level, and hundreds at the five-digit level" (113 classes retired, 486 added). It classifies publications, not results. When a scheme changes, libraries have both frozen old records and recomputed them (Fraser 2019). For 78,063 articles indexed by both MathSciNet and zbMATH, the two services' first-assigned codes agreed with average F1 0.83 at the top level, 0.72 at the second and 0.58 at the third (Bannister and others 2018; the authors work for one of the services). Within Mathlib, communities computed from the dependency graph match the library's own folders and namespaces only weakly (normalised mutual information 0.34, E7).

**Bears on.** H4 (clusters), H11, H2; Q110, Q11.

**Means for Archē.** The classification of mathematics cannot define H4's clusters: it is too coarse and classifies papers. Boundaries drawn by experts are revised by committee each decade, and agreement falls as classes get finer; clusters computed from a dependency graph do not reproduce the groupings people made. If Archē draws boundaries by hand at a much finer grain, it should expect lower agreement and periodic redrawing, and must choose between freezing and recomputing what hangs on a boundary (Q110, Q11) `[our own inference, by analogy]`.

**Confidence.** High for the facts; the analogy to Archē's grain is ours.

`[observation; expert testimony and history; other: classification schemes and the codes two reviewing services assigned, no people studied; bears on H4, H11, H2; sources MSC2020site, Fraser2019, Bannister2018, Li2026]`

### E. Matching the learner's sentence to the formal statement

#### E18. Formal statements in released benchmarks are often unfaithful to their source, and a check certifies validity, not fidelity

**Found.** An audit of the widely used miniF2F benchmark found that "approximately 40% of formal statements across both sets contained an error", with discrepancies between formal and informal statements "for more than half of the problems" (counting informal-side errors too), and 16 problems with no solution as stated (Ospanov and others 2025). In a second benchmark ported between Lean versions, 118 entries (31.8%) had formalisation errors (Poiroux and others 2025). A third paper reports that "16.4% of miniF2F and 38.5% of ProofNet's human-written formal statements contain semantic errors" (a preprint; denominators not seen). Two figures come after review. The Formal Conjectures repository (7,559 research-level statements, with mandatory review by people with Lean and domain expertise, test lemmas, and regular proof and disproof runs by provers) has fixed 291 misformalisations (48% misrepresentation, 35% semantic), and a post-release audit of a frozen set of 100 found 14 unfaithful (a lower bound); its error scheme includes a level where "the informal statement is not as intended", an error in the source. In another benchmark, experts rejected about 28% of statements that several model judges had passed (E19). The Formal Conjectures paper states the distinction: misformalisations "affect fidelity to the informal source rather than formal validity". A prover falsified 22 released benchmark targets, "most of them … errors in the formalization", including one where "Lean reads f 1/2" as f(1)/2. In a large research project, formalising found a hypothesis missing from the informal statement (E4). Every figure concerns writing a formal statement for a given text. None was found for Archē's own case: writing a sentence for a learner against a formal statement that already exists.

**Bears on.** Q99 (blocking), H10, P4, Q164; case-study F1.

**Means for Archē.** A unit marked "machine-checked" can still say something false to the learner, at rates that in these benchmarks ran from about one in seven to two in five. P4's "machine-checked" must never imply that the sentence matches the formal statement; fidelity is a separate claim with its own check. Formalising can also find errors in the human source, as the case study's "if and only if" error would have been found `[our own inference]`.

**Confidence.** High that the rates are large in competition and research benchmarks; how they transfer to textbook statements written against an existing library is unknown.

`[observation (expert audits of benchmarks; a repository's own records); other: formal benchmarks and repositories, checked by Lean and domain experts; mathematicians (one project); bears on H10, P4; sources Ospanov2025, Poiroux2025, ReForm2025, FormalConj2026, FormalMATH2025, Maestro2026, Tao2023PFR]`

#### E19. No check of fidelity is reliable alone; the ones that scale are tests on the formal side

**Found.** *Language-model judges.* On 859 expert-labelled items, frontier models judged faithfulness with accuracy from 77.2% to 85.8% (a preprint). A pipeline of back-translation and a model's equivalence check marked one system's output 97% correct where people found 66% (the samples differed), and in another setting marked it lower than people did. A criterion of two model judges agreed with a human majority on 54 of 59 audited cases across eight translators of 227 university textbook statements; for the best translators most of what it rejected was the judges' error, and "the human majority is not error-free either": Lean showed it had accepted at least three unfaithful outputs (a preprint). *Experts.* In one benchmark of competition statements, 12 checkers ("Olympiad medalist-level human experts") rejected about 28% of statements that several model judges had passed; the benchmark reported a cost of $6.89 a statement. *Formal-to-formal checks.* A measure of equivalence between two formal statements (BEq and its successor) was precise (98–100%) but recognised only 31–48% of true equivalences; it needs a second formal statement and cannot read English. *Tests on the formal side.* Running a prover for a proof or a disproof finds vacuous or false statements that readers missed (two in one benchmark; most of Formal Conjectures' findings); Formal Conjectures requires test lemmas, and 36.4% of its statements are tests or support. *Generating the sentence from the formal statement.* In 2022–2023, models turned formal statements into prose acceptably far more often (76% of 38; 62.3% on ProofNet) than the reverse (25.3%; 13.4%), under a standard the authors call "more relaxed"; no human-evaluated figure with current models was found.

**Bears on.** Q99 (blocking), Q164, P4, P3, H10.

**Means for Archē.** For Q99 the evidence supports no single option. A model's judgement is a filter that errs both ways; a person costs money per statement and still errs; formal-to-formal checks need a second formal statement; generated prose moves the risk to field M. The checks that scale are on the formal side: prover runs for proof and disproof, and test lemmas, run at every update. Our inference: state fidelity as its own claim, record which check stands behind it, and treat Q99's option (d), saying plainly that a checked unit can still misstate, as the honest default until a check is in place; for Q164, the evidence favours options (c) or (d) over (b). Field K owns the pipeline, field H the judges' reliability, field M generated prose.

**Confidence.** Medium: several preprints, competition-level material, 2024–2026 models; the direction (no single check suffices) is consistent across sources.

`[observation (judges and metrics scored against expert labels; one cost record); other: software systems and formal benchmarks, with Lean and mathematics experts as labellers; bears on H10, P3, P4; sources ReForm2025, Ospanov2025, BeyondCompilation2026, FormalMATH2025, Poiroux2025, Liu2025BEq, FormalConj2026, Wu2022, Azerbayev2023]`

#### E20. What a passing formal check says depends on what the item allowed; per-item restriction and dependency audits exist; evidence that writing formal proofs helps learners is exploratory

**Found.** A pass says nothing about which proof was used, and a library lemma or automation can close the goal (case study F7). Two narrowings exist. Verbose Lean, a controlled-language layer for Lean, lets the teacher fix per exercise which lemmas are used silently and what automation is allowed (Massot 2024; five years at one university, anecdotal); Diproche, a checker of proofs in controlled natural language, accepts only steps "sufficiently elementary" for the exercise (Carl and others 2022). And Lean lists every axiom and constant a proof depends on, so an item can refuse a proof that cites a forbidden lemma, though not one in which automation re-derives it (E6). On learners: no controlled study was found, and a 2025 survey says evaluation of the didactic impact of proof assistants "is still at its debut". At one highly selective UK university, 7 students who regularly attended voluntary Lean workshops wrote more precise, more goal-structured paper proofs than 29 others; the authors make no claim about achievement (Thoma and Iannone 2022). In a Swiss pilot with about 5 volunteer Lean students against about 35 others, the Lean students did better on the final examination but not in interviews on proof, and the teachers report "the temptation to rely on automated tactics without fully understanding each step" (Bottoni and others 2025). In a German course of 228 students, Diproche marked 57% of 184 attempts correct and flagged another 16% that "might have been considered correct by a human corrector"; 19% of respondents could find their errors from its messages (self-report, no comparison group). Verbose Lean's designer warns that a syntax "very different from paper proofs makes it a lot harder to transfer proving skills to paper".

**Bears on.** H20, Q98, Q127, P8; field B.

**Means for Archē.** "The system checks it" (H20) holds today only for formal or controlled input, and what a pass proves depends on what the item allowed: restriction per item and an audit of the constants used narrow it (Q98's options b and c). Nothing shows that writing Lean helps adults understand. Whether learners write formal proofs stays a ruling (Q127). Field B should take the classroom evidence `[our own inference]`.

**Confidence.** Low as evidence about learning (5 to 7 self-selected students per study; self-report); high that restriction per item and dependency audits exist.

`[observation (exploratory comparisons; a questionnaire and logs) and expert testimony (designers); undergraduates (first-year, UK, 7 against 29; first-semester, Switzerland, about 5 against 35; first-semester introduction to proof, Germany, 228 enrolled, 127 responding); bears on H20, P8; sources Massot2024, Carl2022, ThomaIannone2022, Bottoni2025, TranMinh2025, MathlibPin]`

#### E21. The checker's verdict does not distinguish two proofs; sameness must be defined on proof terms or scripts, or judged by people, who label proof steps with only fair agreement

**Found.** Lean treats any two proofs of the same proposition as equal (Mathlib's `subsingleton` tactic closes such goals with `proof_irrel`; that the kernel has proof irrelevance is recalled, not opened). The proof terms can still be compared, by their constants or their structure. In proof theory, a test of identity by normalisation makes classical logic trivial under natural requirements: "there is at most one proof with given assumptions and a given conclusion" (Došen 2003). The one tool found that clusters formal proofs into patterns from their tactics and terms (ML4PG) was judged by its authors' case studies ("we do not have a quantitative target"), never against people's judgement of sameness. When fifteen mathematics students labelled the steps of machine-written proofs for correctness and usefulness, they agreed only fairly (Fleiss κ = 0.24) (Welleck and others 2022). No data set that tags proof steps with the moves they make, with a measure of agreement between taggers, was found.

**Bears on.** H6, H3, P8; Q12, Q16, Q25, Q151.

**Means for Archē.** If Archē keeps several formal proofs of a theorem (P8), whether they are one idea cannot be read off the checker. It must be defined on the terms or scripts (shared key lemmas, constants used) or judged by people with a stated test (Q12). Tagging proof steps with techniques (Q25) should expect low agreement unless the vocabulary is tested for agreement first `[our own inference]`.

**Confidence.** Medium: the logic result is general, the link to "same idea" is ours, and the agreement figure is about correctness labels, not moves.

`[expert testimony (a logic result) and observation (a tool's case studies; an annotation study); other: formal systems; undergraduate, master's and doctoral mathematics students (n = 15, one US university) as labellers; bears on H6, H3, P8; sources Dosen2003, MathlibPin, HerasKomendantskaya2014, NaturalProver2022]`

### F. Structures beyond a graph

#### E22. H5's "each proof has its own prerequisites" is an and/or structure that existing theories describe, with a checkable rule against circular holdings and a known cost of computing routes

**Found.** Knowledge space theory, the theory behind the ALEKS system (field G's G9), lets an item have several alternative prerequisite sets: "at least some of the notions in the field may be acquired from different sets of prerequisites", and it is "closely related to the AND/OR graphs of artificial intelligence" (Falmagne and others 1990). In a *surmise system* each item has several *clauses*, any one of which suffices. A *learning space* adds axioms, among them that a learner can go from any state to any larger one "by mastering items one by one"; a finite knowledge space is a learning space exactly when no clause serves more than one item, and learning spaces are exactly the structures called antimatroids (Doignon and Falmagne 2015). Competence-based knowledge space theory maps each learning object to pairs of competencies, one per solution path: "each solution path may involve different subsets of required and of actually tested competencies" (Hockemeyer and others 2003). In a directed hypergraph a single edge joins a set of premises to a conclusion, the shape of one proof; whether a node can be reached is computable in time linear in the size of the structure, but finding the cheapest route when a prerequisite shared by two steps is counted once is NP-hard in general (Gallo and others 1993, citing Italiano and Nanni 1989, not read). Simplicial complexes require every subset of a group to count too, which a proof's premises do not satisfy (Battiston and others 2020). The makers of knowledge spaces add that experts answer only the simplest questions about prerequisites reliably and that building a space is "a highly demanding, data driven enterprise". A record of success "cannot automatically infer which skills this individual possesses, because there may be more than one way to arrive at a solution". The blueprint tool cannot hold alternatives (E4). On one hand-worked example, Q111's case of holding A by a proof from B and B by a proof from A is admitted as a state of a knowledge space but excluded from a learning space; that this holds in general is a conjecture `[our own inference]`.

**Bears on.** H5, H15, H17, P6, P7; Q111, Q13, Q17, Q34.

**Means for Archē.** Q111 is not new: H5's per-proof prerequisites form a surmise system (one clause per proof) or a directed hypergraph, and learning-space axioms are one candidate for the missing rule of well-foundedness, which a validator could check. Reach (H15) is cheap to compute; "hours to a theorem" (P7) must say whether shared prerequisites count once, since that version is hard to compute exactly. Because success does not say which route was used, a learner's record that should feed H17 needs events at the level of proofs. None of this has been tried on proofs or on adults `[our own inference]`.

**Confidence.** High for the mathematics of the structures as the sources state it; the application to Archē and the worked example are ours.

`[expert testimony (formal theories and algorithms); other: formal theories, no people studied; bears on H5, H15, H17, P6, P7; sources Falmagne1990, FalmagneDoignon2015, Hockemeyer2003, Gallo1993, Battiston2020, plastexdepgraph]`

## 3. Structures other than a graph: candidates for the second wave

The ticket gives the assessment of structures other than a graph to the second wave. This section maps what exists and names the candidates; it judges none of them. The order is a suggestion by how much each could settle `[our own inference]`.

| # | Candidate | What it is | Questions it bears on | Maturity | Evidence with learners |
|---|---|---|---|---|---|
| 1 | **Surmise systems and learning spaces** (knowledge space theory), with **directed hypergraphs** | Items with several alternative prerequisite sets; axioms keeping every state reachable item by item; a proof as one edge from its premises to its conclusion (E22) | Q111, Q13, H5, H15, P7 | Forty years of theory; ALEKS at scale on procedural items; hypergraph algorithms standard since the 1970s | Only ALEKS, on narrow procedural school and college items (field G, G9); none for proofs |
| 2 | **Competence-based knowledge spaces** | Each learning object maps to pairs (competencies required, competencies exercised), one pair per solution path | Q17, Q34, H3, H17 (techniques as what a proof exercises) | Research line since the 1990s with prototypes | None found |
| 3 | **Property records** (π-Base's traits), possibly as **ologs** | Each value of a property for an object is a record with its reason; implications are theorems (E16); an olog is a category used as a database schema, whose data can migrate when the schema changes | Q133, Q157, Q07, Q11, H4 | π-Base in public use; ologs a 2011 proposal | None found |
| 4 | **Theory graphs with views** (MMT; "little theories") | Nodes are theories; a view interprets one theory in another, so a theorem proved once travels along it, with proof obligations | Q115, Q34, H9, P6 (a "special case of" link that can be checked) | Mature research systems; one course system (ALeA) built on the same family of formats | ALeA's learner model uses dependencies read off definitions, not views; it predicted exam results of 260 students in an introductory AI course, and on one measure random noise beat every model |
| 5 | **Connections as first-class objects** (nanopublications; reified relations in ontologies such as OntoMathEdu; property graphs) | A connection is its own record with its own reason, provenance, review state and immutable identifier; change is by superseding | Q33, Q34, Q36, Q11, P6, H17 | Nanopublications used in the life sciences; OntoMathEdu in development | None found |
| 6 | **Hierarchical structured proofs** (Lamport; Isabelle's Isar; Leron) | A proof as a tree of numbered claims, each with its own sub-proof; citations outside a step's scope forbidden | Q06, Q05, H6, H20 | In daily use in TLA+ and Isabelle | One study, seen only at second hand: students reading structured proofs discussed key ideas better but did slightly worse on other aspects of comprehension (Fuller and others 2011, not obtained); field B should read it |
| 7 | **Formal concept analysis** | From a table of objects and their attributes, computes every maximal (objects, shared attributes) pair as a lattice; the complements of its intents form a knowledge space | Q110 (clusters computed, not drawn), Q133, H9 | Mature mathematics with software | None found |
| 8 | **Blueprint graphs** | Separate nodes for statements and proofs, each with "uses" lists and states (E4); the standard tool holds one proof per statement and no OR | Q06, P4, H15 | Standard in large Lean projects | None found |
| 9 | **A poset of techniques** (the Tricki) | Each technique article has a set of parents; "how to use X" pages hold knowledge of use apart from X | Q17, Q19, H3 | Stopped growing about 2010; static snapshot | None found |
| 10 | **Inheritance hierarchies of structures** (type-class hierarchies of formal libraries) | "A metric space is a topological space" held as inheritance with shared parents, so one theorem applies at every level below | Q115, H9 | In daily use in Mathlib (recalled, not opened for this report) | None sought |

**What the map says.** No structure other than a graph has been shown to serve people learning mathematics; the nearest evidence is second-hand (row 6) or about prediction, not learning (row 4). The strongest fit to an open question is row 1 for Q111: it already has the and/or shape, a checkable axiom of well-foundedness and known costs. Rows 3 and 5 answer the data-model questions the case study met (facts about examples, connections with their own reasons). Every row strains P5's "a unit is one thing of exactly one kind", since each holds records (clauses, traits, views, connections) that are not units of H4's four kinds. A test the second wave could apply to each: encode the case study's units for the finite-product theorem, with its alternative proofs, and record what fails.

`[expert testimony and observation of documents and software; other: formal theories and systems; students of an introductory AI course (n = 260, prediction); bears on H4, H5, H9, H15, H17, P5, P6, P7; sources FalmagneDoignon2015, Falmagne1990, Hockemeyer2003, Gallo1993, piBaseData, SpivakKent2012, RabeKohlhase2013, Betzendahl2026, Bucur2022, Nevzorova2023, Lamport2012, vanBommel2018, Spoto2010, LeanBlueprint, plastexdepgraph, Tricki]`

## 4. The case study's questions

Each of the 62 questions the case study routed to field E, judged by the ticket's own bar: **answers** (settles it or narrows it to a ruling), **in part** (evidence or working precedents bear on its options), **does not bear**. "Analogy" marks a row whose only support is an analogy. The option named as favoured is our inference unless a finding says otherwise. Count: 0 answers, 55 in part (6 of them by analogy only), 7 do not bear.

**The two blocking questions.**

- **Q01 (blocking): in part.** Formal libraries file one declaration per form (two statement forms of one theorem; three Heine–Borel statements; the tube lemma as four declarations), while reference works keep one item with numbered parts, and 242 of about 590 Mathlib links to Stacks carry a qualifier, mostly naming a part (E1, E15). No test of sameness exists: the library standard leaves it to convention, fingerprints need canonical data, search counts "same or stronger" as a match, and a mechanical check of logical equivalence exists only between two formal statements, recognising under half of true equivalences (E15, E19). Features cannot pick the variant people kept (E11). *Favours* option (b), one statement carrying its forms, with relations "part of", "one direction of", "generalises" as connection types; the test of "a translation that adds nothing" stays open and waits on Q12.
- **Q99 (blocking): in part.** Nothing checks mechanically that a sentence says what a formal statement says. Released formal statements were unfaithful at 14% to about 40%; experts cost money and err; model judges err both ways; formal-to-formal checks need a second formal statement; prover runs and test lemmas catch what readers miss; generated prose is easier for models but graded leniently (E18, E19). No figure exists for Archē's case, prose written against an existing formal statement. *Favours* option (d) as the honest default state, with (a) plus (b) as a filter plus tests on the formal side to lower the rate; (c) moves the risk to field M. Whatever is chosen, "machine-checked" certifies validity, not fidelity.

| Q | Verdict | Evidence | Option favoured |
|---|---|---|---|
| Q02 | in part | Groupprops and Topospaces hold one concept with numbered equal definitions and proofs of equivalence; Mathlib and π-Base pick one definition (E16, E2). Nothing varies by learner. | (b) has a working precedent; (c) none |
| Q03 | in part | Mathlib anchors the general subset form and gives one name to three statements (E2, E15); features cannot pick the kept variant (E11). | None; against automating the choice |
| Q04 | in part | A computable naming rule exists (users × dependencies ÷ size), checked only by prover success; π-Base and the theory explorers refuse what is derivable from what is held; 18% of the undergraduate list's theorems are used by nothing (E8, E13, E16, E9). | A non-derivability rule; not (a), citation |
| Q06 | in part | Structured proofs number steps with a scoping rule; blueprints separate statement and proof; Mathlib points at parts of Stacks items by free-text qualifiers (section 3 rows 6 and 8, E15). | (c) has a precedent |
| Q07 | in part | Mathlib states the negation as a named theorem, including "a product of two normal spaces need not be normal"; π-Base computes counterexamples to converses; discovery programs keep "disproved" with a witness (E5, E13). | (b), (d) and a status with a witness all have precedents |
| Q08 | in part (analogy) | π-Base makes each example space an object with its own identifier and one record per proved property (E16). | Weakly (a) |
| Q09 | in part | Lean records each declaration's axioms, but excluded middle shows only as choice, and named principles (Zorn, the ultrafilter lemma) are theorems, not axioms (E6). | (c), an ambient setting, is Mathlib's; a per-proof record needs a walk over named theorems |
| Q10 | in part | π-Base names rival meanings on the record and keeps aliases; Mathlib's docstring states its convention and the rival one (E16, E2). | (a), with the rival meaning named |
| Q11 | in part | Lasting systems use opaque identifiers with changeable labels; retirement, merging and change of kind have precedents, splits none; Mathlib names expire and may be reused (E14, E3). | (b) |
| Q12 | in part | The checker's verdict cannot decide; one clustering tool was never validated; formal dependencies are computable but not shown to match "same idea" (E21, E7). | None; rules out the checker as decider |
| Q13 | in part | The standard blueprint tool keeps one proof per statement; competence-based knowledge spaces give one record per solution path (E4, E22). | Weakly (a), one unit with variant routes |
| Q15 | in part | Formal practice separates kinds of dependency and certifies "does not use X" by re-checking without X; 74% of Mathlib's edges are inserted (E7). Nothing for prose. | (b) computable for formalised proofs; (d) by re-checking |
| Q16 | does not bear | Lead only: proof clustering might flag an inlined argument, untested (E21). | None |
| Q17 | in part | A technique as a competency a proof exercises; techniques in a poset of parents (section 3 rows 2 and 9). | Nearest (c) |
| Q19 | in part | Mathlib holds the technique as a theorem used as a method, `IsCompact.induction_on`, with its slots as hypotheses; names live in prose; the Tricki keeps "how to use X" apart (E6, row 9). | (c), a use pattern attached to a statement |
| Q20 | in part | Equivalent formulations are separate theorems linked by docstrings; one module gathers about 25 pigeonhole formulations with stated axes of variation (E6). | (a), one unit with sections, has a precedent |
| Q24 | does not bear | Lead only: blueprints show unproved statements under visible states (E4). | None |
| Q25 | in part | No data set tags proof moves; people labelling proof steps agreed only fairly; hand-kept metadata drifts (E21, E4). | Test a vocabulary's agreement before use |
| Q30 | in part (analogy) | Mathlib keeps technique names in docstrings, not identifiers; π-Base keeps aliases (E6, E16). | Weakly (e) |
| Q33 | in part | Reified relations, nanopublications, typed relations with proof pages and theory views are working precedents (section 3 rows 4 and 5, E16). | (a) |
| Q34 | in part | Imports against views, each formally checked; "part of", "direction of", "generalises" across libraries (row 4, E15). No evidence rule for a learner's record. | (b) and (d) have precedents |
| Q36 | in part (analogy) | A database search missed a nine-year-old definition (E11 source); the fingerprint standard allows false alarms but no misses (E15). | Weakly (a), scoped to named sources and dated |
| Q43 | in part | π-Base's false values rest on cited prose; Mathlib proves refutations and also holds a half-proved counterexample with a TODO (E5, E16). | (a) with a reference and (c) have precedents |
| Q47 | in part | Proof length over statement length rewards long proofs and is weak against human selection (E11); formal size measures the formaliser's effort, not the learner's. | Against (c), formal length |
| Q48 | in part | Use counts and PageRank are weak for theorems and strong for definitions; depth of the chain beneath is better for theorems; no goal-relative measure was tested (E8, E9). | Against (c) as sole measure for theorems; (a), (b) untested |
| Q49 | in part | The one mapped syllabus is one country's examination programme: no edges, no techniques, not closed under dependencies; a network ranking recovers its theorems poorly (E9). | None; any rule must add dependencies and an outside input |
| Q50 | in part | Hubs identify by name; one name covers three statements (E15). | Pinning by name pins a family; per-form identifiers avoid it |
| Q58 | does not bear | Nothing in field E speaks to explanations. | None |
| Q62 | does not bear | Nothing in field E speaks to explanations' limits. | None |
| Q64 | does not bear | Nothing in field E speaks to it. | None |
| Q75 | in part | Mathlib's `#explode` gives a numbered dependency table of one proof term, fixed once the proof is chosen (E6). | A dependency-graph key is computable for formal proofs |
| Q98 | in part | A pass does not say which proof; per-item restriction (Verbose Lean, Diproche) and dependency audits exist; automation passes without understanding (E20, E6). | (b) and (c), from existing parts |
| Q101 | in part | States per statement and per proof, local and transitive; "valid" apart from "faithful"; π-Base's consistency check needs no Lean; nothing for techniques or explanations (E4, E18, E16). | (b), state per claim |
| Q102 | in part | Mathlib keeps one proof; blueprints align lemma by lemma by hand; step alignment exists only in teaching languages; no cost figure (E1, E4, E20). | (b), Archē's own project; step alignment unpriced |
| Q103 | in part | Mathlib and Tau Ceti fix the filter definition; the cover form is one theorem with a universe restriction; upkeep follows renames (E2, E3). | None; a one-theorem bridge lowers the cost of either |
| Q104 | in part | Tau Ceti disclaims curation; Mathlib's order is not a teaching order; Groupprops holds equal definitions and textbook references; π-Base, not on the list, holds structured examples (E2, E7, E16). | (c): statements from the formal side, the rest from human sources |
| Q107 | in part | Four models: six-month window, two years, frozen releases, tagged pins; fingerprint records re-open only reviews whose meaning changed (E3). | A frozen learner-facing release with updates behind it |
| Q110 | in part | Expert services agree on fine classes at F1 0.58; computed clusters match a library's own grouping at 0.34; formal concept analysis computes clusters (E17, row 7). | Against relying on (a); the fingerprint standard fits (d)'s search |
| Q111 | in part | Surmise systems and hypergraphs have the shape; learning-space axioms exclude the circular holding on one worked example; reach is linear, cheapest cost NP-hard; the blueprint tool has no OR; people judge dependence both ways (E22, E4, E10). | (b), reach as a least fixed point, with (d) for the record |
| Q115 | in part | Mathlib states at greatest generality; theory views and inheritance hierarchies carry one theorem to every level (E2, section 3 rows 4 and 10). | (a) and (b) with views have precedents |
| Q120 | in part (analogy) | Formal benchmarks give exercises identifiers, versions and errata (E18). | Weakly (b) |
| Q122 | in part | Mathlib keeps one proof; Metamath keeps alternatives and dates each shortening; Graffiti's rule admits only what is strictly better somewhere; explorers drop what is routinely derivable (E1, E13). | (b) per reference start, or (c), which needs Q12 |
| Q123 | in part | A machine-made definition announced as new had been published nine years before (E11 source); π-Base and Mathlib refuse unsupervised AI output (E16, E1). | (c), with the search recorded and scoped |
| Q124 | does not bear | Lead only: semantic markup formats (sTeX) carry notation with meaning; not read beyond a README. | None |
| Q125 | in part | Diffing a human list against a formal proof's dependencies caught missing and dead entries; for prose, people agree only moderately (E4, E10). | (a) as a diff, for formalised items only |
| Q127 | in part | Controlled languages for teaching exist and are used; studies are exploratory with 5 to 7 self-selected users; transfer to paper is the designers' worry (E20). | None; a ruling |
| Q129 | in part | Libraries separate refuted from proved; "open" and "known but unformalised" share one marker; "independent" appears only in prose or as a plan (E5, E13). | (b), a sourced status field |
| Q131 | in part | Mathlib prefers the more general statement and sometimes keeps two forms; links into Stacks carry generalisation notes (E2, E15). | (b), a restatement in Archē's project |
| Q132 | in part | Groupprops and Topospaces record which textbooks define a notion and on which page; π-Base requires a reference per record; one Mathlib link names which proof it follows (E16, E3). | (b), sources actually read |
| Q133 | in part | π-Base holds object–property records but not constructions; Groupprops holds "survives this construction" with proofs; FindStat holds maps (E16). | (c) and parts of (a); a ruling |
| Q135 | in part | π-Base re-deduces at every change; fingerprint records re-open only reviews whose meaning changed, for formal statements; the DLMF logs old text (E16, E3, E14). | (a), limited by fingerprint |
| Q150 | in part | Mathlib fixes the coarsest topology for pairs and functions on an index type for n factors; homeomorphisms between them exist (E2; `Homeomorph.piFinTwo`, our observation). | None; the upstream bridge lowers either cost |
| Q151 | in part | Normalisation trivialises proof identity in classical logic; the axiom record cannot separate a proof by complements from another classical proof (E21, E6). | None; needs a criterion other than normalisation |
| Q152 | in part | Mathlib flags unused hypotheses; Mizar warns that automatic weakening made π odd (E2). | (a) with a human check, or (c) |
| Q153 | in part | π-Base requires dependencies "before or alongside"; Mathlib points into Stacks with part qualifiers; libraries of statements without proofs stalled (E16, E15, section 5 on P9). | (c) and (d) have precedents; against unattended stubs |
| Q155 | does not bear | Nothing in the formal record holds a technique's failure examples or relatives (E6). | None |
| Q157 | in part | π-Base practises a property record with value, references and reason, tables computed (E16). | (d); a ruling |
| Q161 | in part (analogy) | The formal record keeps no order among techniques (E6); knowledge-space makers say experts answer only simple prerequisite queries reliably (E22). | Weakly (c), computed |
| Q162 | in part | `IsCompact.induction_on`'s four hypotheses are the technique's slots, fixed by the theorem; the property is chosen at each use (E6). | Slots fixed for the technique |
| Q164 | in part | Model judges over- and under-accept; experts rejected about 28% of what judges passed; policies differ (Mathlib needs a defending expert, Tau Ceti uses adversarial AI review, π-Base refuses unedited AI output) (E19, E1, E2, E16). | (c) or (d) over (b) |

## 5. What the evidence says about each hypothesis

Only hypotheses this field bears on are listed. "Against" means the evidence goes against the hypothesis as worded.

| Hypothesis | Verdict | Findings |
|---|---|---|
| H3 (techniques understood like theorems; "where else" shown) | Sharpen. For techniques with an exact form, the formal library holds them as theorems with slots, and "where else" can be listed from their uses; techniques without one have no formal home, and tagging proof steps has low agreement. | E6, E21 |
| H4 (small units of four kinds in organic clusters) | Against as a complete list of kinds: working databases need property records, relations between properties and maps. Clusters: the classification of mathematics is far too coarse, and computed clusters do not reproduce human groupings. | E16, E17, E5 |
| H5 (many proofs, each with its own prerequisites) | Supported as a structure (surmise systems, hypergraphs); not supported by Mathlib or the blueprint tool, which keep one proof; Metamath keeps alternatives. | E22, E1, E4 |
| H6 (idea and packaging; variants grouped) | Unsettled. The checker cannot tell proofs apart; no validated test of "same idea" exists in this field. | E21 |
| H7 (making definitions and conjectures practised) | A written catalogue of moves exists, from discovery programs; never checked against mathematicians; one tiny practice study. | E13, E11 |
| H8 (proofs simplified; who produced them does not matter) | Sharpen. Metamath shows dated shortening at scale. "Does not matter" goes against what discovery programs show: their records rest on human selection, and machine output needed a person's veto. | E1, E12 |
| H9 (unity where it exists) | Typed relations, theory views and maps make unity computable; no test with learners. | E16, section 3 |
| H10 (git, validation, Lean, review; external libraries) | Supported in direction, with three corrections: a formal check certifies validity, not fidelity; upstream names change by hundreds a month; upstream contribution is open only to work an expert defends. | E18, E3, E1 |
| H11 (no drafted canon; importance from the network; source list) | Against as worded for theorems: used-by counts recover a syllabus's definitions well and its theorems poorly, and the canon is not in the graph. The formal fallback is not neutral, and Tau Ceti disclaims curation. Its source list omits π-Base and ProofWiki, which hold examples and proofs as units. | E8, E9, E2, E16 |
| H15 (unlocking by intelligible statement and a proof in reach) | Sharpen. Reach is cheap to compute on an and/or structure; "needed to state" against "needed to prove" is working practice; compiler dependencies are not prerequisites; people agree only moderately on prerequisites. | E22, E4, E7, E10 |
| H16 (curricula computed) | A syllabus is a list of topics, not closed under dependencies, with no techniques; a computed curriculum needs outside input. | E9, E8 |
| H17 (progress on connections) | Precedents exist for connections as records of their own; a record of success does not say which route was used, so it needs events at the level of proofs. | E22, section 3 row 5 |
| H18 (choosing theorems to find oneself) | "Hard but within reach" is the best-specified machine criterion; one small study of a conjecture loop needed a teacher to control difficulty. | E13 |
| H20 (the system checks a proof) | Holds only for formal or controlled input; what a pass proves depends on what the item allowed. | E20 |
| P3 (AI spent at authoring) | A judge spent when the library is made could supply knowledge of the canon (E8); fidelity checks by models are filters, not checks (E19). | E8, E19 |
| P4 (three visible states) | Against as three states: practice needs states per statement and per proof, local and transitive, and fidelity apart from validity. | E4, E18 |
| P5 (one thing of exactly one kind) | Strained by every working database and every structure in section 3. | E16, section 3 |
| P6 (checkable reasons; "no connection is known") | Reasons are checkable mechanically only where a formal proof exists; an absent value in a property table is the working form of "not known". | E4, E7, E16 |
| P7 (estimated hours) | Must say whether shared prerequisites count once; that version is NP-hard in general. | E22 |
| P8 (alternative proofs in Archē's own Lean project) | Premise supported for Mathlib; against for upstream libraries in general (Metamath keeps alternatives). | E1 |
| P9 (gaps on routes set build order) | Libraries of statements without proofs stalled when nothing drove them: the Formal Abstracts project says it is "in a design phase" and "not actively seeking contributions", and a Mathlib "roadmap" folder "sat untouched for a year" (forum, 2021). Weak, and indirect. | sources FormalAbstracts, ZulipFAmaint |

## 6. What was left out, and follow-ups

**Left out, with proposed follow-ups.**

1. **Human-authored informal "uses" graphs** (ProofWiki, Stacks project). The nearest analogue to P6's per-proof reasons; not examined. Follow-up: compare the Stacks references with Mathlib's dependencies for the roughly 400 tags Mathlib cites.
2. **The one human prerequisite list at proof level this wave has.** Compare Mathlib's dependencies of `IsCompact.prod` with the case study's hand-written "to read" lists. One theorem; cheap.
3. **Gangloff's dependency height on the undergraduate list alone**, and Groupprops' "importance rank" field against network measures. Both are human or near-human references not yet used.
4. **The nLab and Kerodon**, on H11's list, were not read here: their page structure and treatment of rival definitions bear on Q02 and Q10. A teardown for field F.
5. **Libraries whose checked text is readable prose** (Naproche and its language ForTheL, Lurch) as a library format, not a learner tool: if the learner's sentence is itself the checked object, Q99's gap narrows. What has been formalised in them, at what cost.
6. **Whether the Isabelle Archive of Formal Proofs keeps several proofs**, and how Mathematical Components is organised.
7. **Recent discovery systems in which people chose the targets** (Davies and others 2021; FunSearch; the Ramanujan Machine), recalled, not opened; unlikely to change E11 or E12.
8. **Automatic classification of papers by subject class** against editors' codes.

**Sources that matter and could not be read; the owner may want to fetch them.**

- Ritchie and Hanna (1984), "AM: a case study in AI methodology", *Artificial Intelligence* 23(3): the main critique of AM's record (E12).
- Quaresma and Graziani (2026), a survey of experts on what makes geometric theorems interesting; and Tanswell and Inglis, "Interesting and Important Mathematics" (preprint): the most direct evidence on what mathematicians single out (E11). Seen only through another paper or a snippet.
- The text of the IFLA Library Reference Model (2017) (E15): every route failed; read only as quoted on slides.
- Bianchetti and Venturi (2023), "Formal ontology and mathematics: a case study on the identity of proofs", *Topoi* 42(1) (E15): abstract only.
- Fuller and others (2011, 2014), on reading structured proofs (section 3 row 6): not obtained.
- Gangloff's released data, which would give the undergraduate-list figure directly: no address found.

**Hand-offs to other fields.** B: the classroom evidence on Lean and Diproche (E20) and structured proofs (row 6). D: proof identity beyond formal systems (E21, E15), and Gangloff's split between what theorems contain and what definitions enable. F: teardowns of π-Base, Groupprops and ALeA. G: replaying logs to compare learner-model updates (row 4); the agreement ceilings of E10 for any check of a prerequisite list. H: the reliability of model judges (E19). K: prover runs and test lemmas as a gate on every formal statement, the per-statement cost of review, dependency audits of learner proofs, and route costs on a hypergraph at Archē's scale (E19, E20, E22). M: generated prose and step alignment (E19, Q102).

## 7. Sources and how each was read

Labels as defined in 1.4. "Used in" names the findings or sections that rest on each source; "background" means read for orientation, not cited for a claim. Our own counts and computations are in 9.3. Sources flagged for the owner are listed in section 6.

### 7.1 Formal libraries, tools and their code

| Key | Source | How read | Used in |
|---|---|---|---|
| MathlibPin | mathlib4 at the commit pinned in lean/lakefile.toml, 6ebcce37335bcb6bca64596e5d57bb3035648030 (22 Nov 2026): the files and lines named in each finding <https://github.com/leanprover-community/mathlib4> | Read in part (named lines; scripted counts) | E1–E3, E6, E15, E21 |
| MathlibCounterexamples | mathlib4 Counterexamples/ and lakefile.lean at the pinned commit 6ebcce37 <https://github.com/leanprover-community/mathlib4> | Read in part (headers and main declarations of all 31 files) | E5 |
| MathlibWanted | mathlib4 Wanted/ at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (two files in full; the rest counted) | E5 |
| MathlibDocsLists | mathlib4 docs/100.yaml and docs/1000.yaml at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (entries on independence) | E5 |
| MathlibLogicBasic | mathlib4 Mathlib/Basic/Logic/Basic.lean (library notes on decidability) at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (lines 225–275) | E6 |
| MathlibAxiomTests | mathlib4 tests and workflow files on axioms (Ring.lean, SplitIfs.lean, AssertNoSorry.lean, daily.yml) at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (AssertNoSorry in full) | E6 |
| MathlibCompact | mathlib4 Topology/Compactness/Compact.lean, Lindelof.lean, AlgebraicGeometry/Morphisms/QuasiCompact.lean and 25 call sites, at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (lines quoted) | E6 |
| MathlibPigeonhole | mathlib4 Combinatorics/Pigeonhole.lean at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (module docstring) | E6 |
| MathlibExplode | mathlib4 Tactic/Explode.lean at the pinned commit <https://github.com/leanprover-community/mathlib4> | Read in part (lines 1–215) | E6 |
| LeanCollectAxioms | Lean 4 src/Lean/Util/CollectAxioms.lean, tag v4.37.0-rc1 <https://github.com/leanprover/lean4> | Read in full | E6 |
| MathlibStyle | Mathlib style guide <https://mathlib.org/contribute/style.html> | Read in part (Deprecation section) | E3 |
| MathlibContribute | Mathlib, How to contribute <https://mathlib.org/contribute/index.html> | Read in part (scope, reviewers, AI) | E1, E2 |
| MathlibCommunity2020 | The mathlib Community. The Lean Mathematical Library. CPP 2020 <https://arxiv.org/pdf/1910.09336> | Read in part (§1, 3, 4.1, 7, 8.3–8.4; 2019, Lean 3) | background |
| Baanen2025 | Baanen et al. Growing Mathlib: maintenance of a large scale mathematical library. arXiv:2508.21593v2, 2025 <https://arxiv.org/pdf/2508.21593v2> | Read in part (§1–4, 6–8; §5.2–5.3 not read) | E2 |
| ZulipDiffProofs, ZulipAltProofs, ZulipFormalizingDiff, ZulipRedundancy, ZulipGenMulti, ZulipFAmaint | Lean Zulip archive threads, 2021–2026 <https://leanprover-community.github.io/archive/…> | Read in full | E1, E2 |
| ZulipDepGraph | Lean Zulip, "output the dependencies between theorems as a directed graph", Oct 2023 <https://leanprover-community.github.io/archive/stream/217875-Is-there-code-for-X%3F/topic/output.20the.20dependencies.20between.20theorems.20as.20a.20directed.20graph.html> | Read in part | E7 |
| MathComp | math-comp CONTRIBUTING.md, CHANGELOG.md (master, 30 Nov 2026) <https://github.com/math-comp/math-comp> | Read in part | E3 |
| AFP | Archive of Formal Proofs: About, Submission, Statistics <https://isa-afp.org> | Read in part | E3 |
| Luan2025 | Luan et al. Why the Proof Fails in Different Versions of Theorem Provers. FSE 2025 (venue: search snippet only) <https://zhehou.github.io/papers/Empirical_Study_of_Compatibility_Issues_in_Isabelle.pdf> | Read in part (§1, 4.1, 4.2 start, Findings) | E3 |
| Bancerek2018 | Bancerek et al. The Role of the Mizar Mathematical Library… J. Autom. Reasoning 61 (2018) <https://Europe PMC PMC6044251> | Read in part (storage; revisions) | E1, E2, E3 |
| Metamath_setmm | Metamath set.mm, branch develop, commit f4a03f6cc268a3a00b09ee9f0c6df23d87a105b3 (30 Nov 2026) <https://github.com/metamath/set.mm> | Processed in full by script (our count of labels and comments); one comment read | E1 |
| TauCeti2026 | Tau Ceti README, main, 30 Nov 2026 <https://github.com/TauCetiProject/TauCeti> | Read in full | E2 |
| LeanPool | Lean Pool README <https://github.com/Vilin97/lean-pool> | Read in full | E1 |
| FLTreadme | FLT README (HEAD 9b20655) <https://github.com/ImperialCollegeLondon/FLT> | Read in full | background |
| Freek100 | Wiedijk, Formalizing 100 Theorems (modified 2026-11-01) <https://cs.ru.nl/~freek/100/> | Read in part (header and tail; list parsed by script) | E1 |
| FormalAbstracts | Formal Abstracts project page <https://formalabstracts.github.io> | Read in full | section 5 (P9) |
| Hales2018 | Hales, Formal Abstracts in Mathematics, ICMS 2018 slides <https://bertini.nd.edu/ICMS2018/HalesICMS2018.pdf> | Read in part (keyword search) | background |
| LeanBlueprint | Massot, leanblueprint README; plastexdepgraph README <https://github.com/PatrickMassot/leanblueprint> | Read in full | E4, section 3 |
| plastexdepgraph | Massot, plastexdepgraph (commit e06ff826) and leanblueprint (commit 56e066d3) source code; plasTeX TeX.py at master <https://github.com/PatrickMassot/plastexdepgraph> | Read in part (depgraph.py lines 77–115, 205–235, 268–306; blueprint.py lines 196–240) | E4, E22 |
| Tao2023PFR | Tao, Formalizing the proof of PFR in Lean4 using Blueprint, blog, 18 Nov 2023 <https://terrytao.wordpress.com/2023/11/18/…> | Read in part (post body) | E4, E18 |
| Zhu2026 | Zhu, Monticone, Avigad, Welleck, "LeanArchitect: Automating Blueprint Generation for Humans and AI", arXiv:2601.22554v1 <https://arxiv.org/abs/2601.22554> | Read in full | E4 |
| ProofPatch2026 | Che, Xu, Xiang, Khan. ProofPatch. arXiv:2611.01357v1, Oct 2026 <https://arxiv.org/pdf/2611.01357> | Read in part (§1–3, 5, 7.1–7.3, 7.7) | E3 |
| Blanchette2015 | Blanchette, Haslbeck, Matichuk, Nipkow, "Mining the Archive of Formal Proofs", CICM 2015, LNCS 9150 <https://www21.in.tum.de/~nipkow/pubs/cicm15.pdf> | Read in part (§1–2; nothing on maintenance) | background |
| Huch2022 | Huch, "Structure in Theorem Proving: Analyzing and Improving the Isabelle Archive of Formal Proofs", arXiv:2209.13305 <https://arxiv.org/pdf/2209.13305> | Read in full | background |
| Alama2012 | Alama, Mamane, Urban, "Dependencies in Formal Mathematics: Applications and Extraction for Coq and Mizar", arXiv:1109.3687v2 <https://arxiv.org/pdf/1109.3687> | Read in part: abstract, §1–2, §4 (part), §6.1–6.2 | E7 |
| LeanProofIrrel | Lean 4 kernel: definitional proof irrelevance for Prop <https://—> | Recalled, not opened | E21 |

### 7.2 Networks, importance and prerequisites

| Key | Source | How read | Used in |
|---|---|---|---|
| Li2026 | Li, Peng, Severini, Shafto, "The Network Structure of Mathlib", arXiv:2604.24797v2, 4 May 2026, 66 pp. <https://arxiv.org/pdf/2604.24797> | Read in part: §1–6 (pp. 1–11) in full; App. A.2.1, B.2.1–B.2.4, C.2.2 (Tables 12–18 and text), C.2.8, C.2.10 (part), C.4.3–C.4.4 | E7, E8, E9, E17 |
| MathlibGraphData | Mathlib declaration graph released with Li and others (2026): HuggingFace data set MathNetwork/MathlibGraph (now CloK-Lab/MathlibGraph), revision 8c706461; files v2/declaration/metrics.csv and mathlib_edges.csv; Mathlib commit 534cf0b8f5267c3f20bf52f932ad5f9834187c35 <https://huggingface.co/datasets/MathNetwork/MathlibGraph> | README read in full; data processed in full (our computation) | E9 |
| MathlibYAML | mathlib4 `docs/undergrad.yaml`, `docs/1000.yaml`, `docs/100.yaml`, `docs/overview.yaml`, branch master, fetched 30 Nov 2026 <https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/> | Read in part (headers, Topology section, grep hits), plus our own computation over each whole file | E9 |
| Gangloff2026 | Gangloff, S. (2026). What makes a theorem interesting? Operationalizing interestingness for open-ended exploration. arXiv:2611.02905 (preprint). <https://arxiv.org/pdf/2611.02905> | Read in part: main text in full; appendices A.4, B.1, B.2, B.4, B.5, C, F.1–F.3, F.6 and G in part | E8, E11 |
| Kaliszyk2014 | Kaliszyk, Urban, "Learning-assisted Theorem Proving with Millions of Lemmas", arXiv:1402.3578 <https://arxiv.org/pdf/1402.3578> | Read in part: §1, §5.3–7.1, §8 | E8 |
| Berczi2025 | Bérczi, Dong, Ju, Xu, "Connected Theorems: A Graph-Based Approach to Evaluating Mathematical Results", arXiv:2508.17596v2, 28 Mar 2026 <https://arxiv.org/pdf/2508.17596> | Read in part: §1–3, §4.1, §5, App. A | E8 |
| Gonzaga2014 | Gonzaga, Barbosa, Xexéo, "The network structure of mathematical knowledge according to the Wikipedia, MathWorld, and DLMF online libraries", Network Science 2(3), 2014; arXiv:1212.3536 <https://arxiv.org/pdf/1212.3536> | Read in part: abstract, §5 | E8 |
| Liang2015 | Liang, Wu, Huang, Giles, "Measuring Prerequisite Relations Among Concepts", EMNLP 2015, pp. 1668–1674 <https://www.cs.cmu.edu/~ark/EMNLP-2015/proceedings/EMNLP/pdf/EMNLP193.pdf> | Read in full | E10 |
| Pan2017 | Pan, Li, Yao, Tang et al., "Prerequisite Relation Learning for Concepts in MOOCs", ACL 2017 <https://keg.cs.tsinghua.edu.cn/persons/jietang/publications/ACL17-Pan-et-al-Prerequisite-Relationship-MOOCs.pdf> | Read in part: §4.1–4.3, Tables 1–3 | E10 |
| Gordon2016 | Gordon, Zhu, Galstyan, Natarajan, Burns, "Modeling Concept Dependencies in a Scientific Corpus", ACL 2016, pp. 866–875 <https://aclanthology.org/P16-1082.pdf> | Read in part: §5–6 | E10 |
| Liang2018 | Liang, Ye, Wang, Pursel, Giles, "Active Learning of Strict Partial Orders: A Case Study on Concept Prerequisite Relations", arXiv:1801.06481 <https://arxiv.org/pdf/1801.06481> | Read in part: abstract, §5.1 | E10 |
| TanswellInglis2025 | Tanswell, Inglis, "Interesting and Important Mathematics", preprint <https://philsci-archive.pitt.edu/29996/> | Search snippet only | section 6 (flagged) |

### 7.3 Discovery programs and interest

| Key | Source | How read | Used in |
|---|---|---|---|
| Colton1999 | Colton, S., Bundy, A., Walsh, T. (1999). Automatic Concept Formation in Pure Mathematics. IJCAI-99, 786–792 (author copy). <https://cgi.cse.unsw.edu.au/~tw/cbwijcai99.pdf> | Read in full | E11 |
| Colton2000 | Colton, S., Bundy, A., Walsh, T. (2000). On the notion of interestingness in automated mathematical discovery. Int. J. Human-Computer Studies 53(3):351–375 (author copy). <https://cgi.cse.unsw.edu.au/~tw/IJHCS00.pdf> | Read in part (sections 1, 2.1, 2.3, 3.1, 4–4.2, 5 end, 6) | E11, E12, E13 |
| DeLaVina | DeLaViña, E. Some history of the development of Graffiti (2003, revised 2004); in Graphs and Discovery, DIMACS 69 (2005). <https://www.uhd.edu/documents/academics/sciences/history.pdf> | Read in part (sections 1, 2, 3.1–3.4, 3.7, 4.4, 5, 6) | E12, E13 |
| Davila2024 | Davila, R. Automated Conjecturing with TxGraffiti. arXiv:2409.19379 (v2, May 2026). <https://arxiv.org/pdf/2409.19379> | Read in part (1, 2, 4.2–4.3, 5 end, 6, 7) | E12, E13 |
| Davila2025 | Davila, R., Brimkov, B., Pepper, R. (2025). In Reverie Together: Ten Years of Mathematical Discovery with a Machine Collaborator. arXiv:2507.17780. <https://arxiv.org/pdf/2507.17780> | Read in full | E12 |
| LenatBrown1983 | Lenat, D. B., Brown, J. S. (1983). Why AM and Eurisko Appear to Work. AAAI-83, 236–240 (journal version: Artificial Intelligence 23(3):269–294, 1984, not read). <https://cdn.aaai.org/AAAI/1983/AAAI83-059.pdf> | Read in part (abstract, representation sections; OCR garbled) | E12 |
| RitchieHanna1984 | Ritchie, G. D., Hanna, F. K. (1984). AM: A case study in AI methodology. Artificial Intelligence 23(3):249–268. <https://aitopics.org/doc/classics:BA5CE956 (page only)> | Search snippet only | E12 (flagged) |
| Tsoukalas2025 | Tsoukalas, G., Saha, R., Thakur, A., Reguyal, S., Chaudhuri, S. (2025). Learning Interestingness in Automated Mathematical Theory Formation. NeurIPS 2025; arXiv:2511.14778. <https://arxiv.org/pdf/2511.14778> | Read in part (main text in full; appendix A.4–A.5, checklist) | E11 |
| Patel2026 | Patel, N., Rammal, A., Hayat, A., Munos, R., Kempe, J. (2026). Learning to Discover Interesting Mathematics. arXiv:2609.28603. <https://arxiv.org/pdf/2609.28603> | Read in part (abstract, 1, 3.1–3.2, 4) | E11 |
| Poesia2024 | Poesia, G., Broman, D., Haber, N., Goodman, N. D. (2024). Learning Formal Mathematics From Intrinsic Motivation. NeurIPS 2024; arXiv:2407.00695. <https://arxiv.org/pdf/2407.00695> | Read in part (1, 4.2, 5) | E13 |
| Johansson2011 | Johansson, M., Dixon, L., Bundy, A. (2011). Conjecture Synthesis for Inductive Theories. J. Automated Reasoning 47:251–289 (authors' draft, 29 May 2010). <https://www.cse.chalmers.se/~jomoa/papers/ConjSynthesisJAR2011.pdf> | Read in part (abstract, 1, 10.2–10.4, conclusion) | E11 |
| Claessen2013 | Claessen, K., Johansson, M., Rosén, D., Smallbone, N. (2013). Automating Inductive Proofs using Theory Exploration. CADE-24, LNCS 7898. <https://www.cse.chalmers.se/~jomoa/papers/hipspec-cade.pdf> | Read in part (4, Table 1) | E11 |
| Johansson2014 | Johansson, M., Rosén, D., Smallbone, N., Claessen, K. (2014). Hipster: Integrating Theory Exploration in a Proof Assistant. CICM 2014; arXiv:1405.3426. <https://arxiv.org/pdf/1405.3426> | Read in full | E11, E13 |
| Johansson2021 | Johansson, M., Smallbone, N. (2021). Conjectures, Tests and Proofs: An Overview of Theory Exploration. VPT 2021, EPTCS 341; arXiv:2109.03721. <https://arxiv.org/pdf/2109.03721> | Read in part (1, 2.3, 4, 5) | E11 |
| Brankovic2014 | Brankovic, L., Muir, A., Giggins, H. (2014). Teaching Mathematical Reasoning: From Textbooks to Software. AAEE 2014. <https://aaee.net.au/wp-content/uploads/2018/10/AAEE2014-Brankovic_Muir_Giggins-Teaching_mathematical_reasoning.pdf> | Read in part (abstract, method, evaluation) | E13 |
| Mishra2025 | Mishra, S., et al. (2025/2026). A Matter of Interest: Understanding Interestingness Judgments of Math Problems in Humans and Language Models. arXiv:2511.08548. <https://arxiv.org/pdf/2511.08548> | Read in part (abstract, introduction) | handed to H |

### 7.4 Databases, classification and identity

| Key | Source | How read | Used in |
|---|---|---|---|
| StacksTags | Stacks project, "Tags explained" <https://stacks.math.columbia.edu/tags> | Read in full | E14 |
| StacksTagsFile | Stacks project, tags/tags, HEAD a04446e5 <https://raw.githubusercontent.com/stacks/stacks-project/master/tags/tags> | Read in part | E14 |
| OEISkeywords | OEIS, "Explanation of terms"; keyword:dead search <https://oeis.org/eishelp2.html> | Read in part | E14 |
| Sloane2018 | N. J. A. Sloane, "The On-Line Encyclopedia of Integer Sequences", Notices AMS (2018), arXiv:1805.10343 <https://arxiv.org/pdf/1805.10343> | Read in part | E14 |
| DLMFerrata | NIST DLMF, Errata, v1.2.8 <https://dlmf.nist.gov/errata/> | Read in part | E14 |
| Combes2024 | L. Combes, J. Jones, J. Paulhus, D. Roe, M. Roy, S. Schiavone, "Creating a dynamic database of finite groups", arXiv:2409.09189 <https://arxiv.org/pdf/2409.09189> | Read in part | E14 |
| LMFDB2015 | J. Cremona, "The L-functions and modular forms database project", arXiv:1511.04289v2 (2016) <https://arxiv.org/pdf/1511.04289> | Read in part | E14 |
| piBaseData | π-Base data, commit 3e5220e8 <https://github.com/pi-base/data> | Read in part | E5, E16 |
| piBaseWeb | π-Base software, commit 3420abcb, compile/src/validations.ts <https://github.com/pi-base/web> | Read in part | E5, E16 |
| Groupprops | Groupprops, "Nilpotent group" (wikitext) <https://groupprops.subwiki.org/wiki/Nilpotent_group> | Read in part | E16 |
| Topospaces | Topospaces, "Compact space" (wikitext) <https://topospaces.subwiki.org/wiki/Compact_space> | Read in part | E16 |
| FindStat2014 | C. Berg, V. Pons, T. Scrimshaw, J. Striker, C. Stump, "FindStat – the combinatorial statistics database", arXiv:1401.3690 <https://arxiv.org/pdf/1401.3690> | Read in full | E16 |
| WikidataQuery | Wikidata Query Service, 30 Nov 2026 <https://query.wikidata.org/> | Read in full (rows returned) | E15 |
| Billey2013 | S. C. Billey, B. E. Tenner, "Fingerprint databases for theorems", Notices AMS 60(8) (2013), arXiv:1304.3866 <https://arxiv.org/pdf/1304.3866> | Read in full | E15 |
| SLRLN2018 | "IFLA-LRM" slides, Tech Expo 2018, St. Louis Regional Library Network (presenter not identified), quoting IFLA LRM 2017 <https://stlouisregionallibrarynetwork.wildapricot.org/resources/Documents/Tech%20Expo%202018/IFLA-LRM.pdf> | Read in part | E15 |
| Bianchetti2023 | M. Bianchetti, G. Venturi, "Formal Ontology and Mathematics: A Case Study on the Identity of Proofs", Topoi 42(1) 307–321 (2023) <https://link.springer.com/article/10.1007/s11245-022-09864-4> | Abstract only | E15 (flagged) |
| Gao2024 | G. Gao, H. Ju, J. Jiang, Z. Qin, B. Dong, "A Semantic Search Engine for Mathlib4", arXiv:2403.13310v2 <https://arxiv.org/pdf/2403.13310> | Read in part | E15 |
| Lu2025 | J. Lu, K. Emond, K. Yang, S. Chaudhuri, W. Sun, W. Chen, "Lean Finder", ICLR 2026, arXiv:2510.15940v2 <https://arxiv.org/pdf/2510.15940> | Read in part | E15 |
| Schubotz2023 | M. Schubotz et al., "Bravo MaRDI: A Wikibase Powered Knowledge Graph on Mathematics", arXiv:2309.11484 <https://arxiv.org/pdf/2309.11484> | Read in part | E14 |
| sTeXREADME | sTeX README (CTAN) <https://tug.ctan.org/macros/latex2e/contrib/stex/README.md> | Read in full | Q124 |
| MSC2020site | MR and zbMATH, "MSC2020" page and CSV <https://msc2020.org/> | Read in full; CSV read in part | E17 |
| Fraser2019 | C. Fraser, "Mathematics in classification systems", ISKO Encyclopedia of Knowledge Organization (v1.0, 2019) <https://www.isko.org/cyclo/mathematics> | Read in part | E17 |
| Bannister2018 | A. Bannister, F. G. Müller, M.-C. Müller, O. Teschke, "Editorial – On the Road to MSC 2020", EMS Newsletter June 2018, pp. 3–4 <https://ems.press/content/serial-article-files/10189> | Read in full | E17 |

### 7.5 Matching text to formal statements; learners and proof identity

| Key | Source | How read | Used in |
|---|---|---|---|
| Ospanov2025 | Ospanov, Farnia, Yousefzadeh. miniF2F-Lean Revisited. NeurIPS 2025; arXiv:2511.03108v1 <https://arxiv.org/pdf/2511.03108> | Read in part (abstract, §1–5, §7–8, App. H) | E18, E19 |
| Poiroux2025 | Poiroux et al. Reliable Evaluation and Benchmarks for Statement Autoformalization. EMNLP 2025; arXiv:2406.07222 <https://arxiv.org/pdf/2406.07222> | Read in part (abstract, §1–4, A.1–A.2, Limitations) | E18, E19 |
| ReForm2025 | ReForm: Reflective Autoformalization… arXiv:2510.24592 <https://arxiv.org/pdf/2510.24592> | Read in part (abstract, §1, §4.5, ethics) | E18, E19 |
| FormalConj2026 | Firsching, Lezeau, Mercuri, Horváth et al. Formal Conjectures. arXiv:2605.13171v2 <https://arxiv.org/pdf/2605.13171> | Read in part (abstract, §2–4) | E5, E18, E19 |
| FormalMATH2025 | FormalMATH: Benchmarking Formal Mathematical Reasoning of LLMs. arXiv:2505.02735 <https://arxiv.org/pdf/2505.02735> | Read in part (abstract, §1, §3 verification) | E18, E19 |
| BeyondCompilation2026 | Zhang, Gallardo Candela, Murthy, Xie, Wang, Raissi. Beyond Compilation. arXiv:2606.31002v4 <https://arxiv.org/pdf/2606.31002> | Read in part (abstract, §1, §2.3, limitations) | E19 |
| Maestro2026 | Maestro: Agentic Formal Proof Development by Coordination. arXiv:2610.25920 <https://arxiv.org/pdf/2610.25920> | Read in part (App. C, C.1) | E18 |
| Liu2025BEq | Liu et al. Rethinking and Improving Autoformalization: Towards a Faithful Metric… ICLR 2025 <https://proceedings.iclr.cc/paper_files/paper/2025/file/d630537fc4402cfa3ebbc7450a0cac91-Paper-Conference.pdf> | Read in part (abstract, §1–2) | E19 |
| Wu2022 | Wu et al. Autoformalization with Large Language Models. NeurIPS 2022; arXiv:2205.12615 <https://arxiv.org/pdf/2205.12615> | Read in part (§4.4, §6.2) | E19 |
| Azerbayev2023 | Azerbayev et al. ProofNet. arXiv:2302.12433 <https://arxiv.org/pdf/2302.12433> | Read in part (§3–5.1) | E19 |
| TaoBench2026 | Taylor, Zhang et al. TaoBench. arXiv:2603.12744v1 <https://arxiv.org/pdf/2603.12744> | Read in part (abstract, App. A labels) | background |
| Massot2024 | Massot. Teaching Mathematics Using Lean and Controlled Natural Language. ITP 2024, LIPIcs 27 <https://drops.dagstuhl.de/…/LIPIcs.ITP.2024.27.pdf> | Read in part (§2, parts of §3–4, conclusion) | E20 |
| Carl2022 | Carl, Lorenzen, Schmitz. Natural Language Proof Checking in Introduction to Proof Classes – First Experiences with Diproche. ThEdu'21, EPTCS; arXiv:2202.08131 <https://arxiv.org/pdf/2202.08131> | Read in part (abstract, §1–2, §5) | E20 |
| ThomaIannone2022 | Thoma, Iannone. Learning about Proof with the Theorem Prover LEAN: the Abundant Numbers Task. IJRUME 8(1):64–93 (2022) <https://link.springer.com/content/pdf/10.1007/s40753-021-00140-1.pdf> | Read in part (all but the theoretical framework and the score-3 and score-1 cases) | E20 |
| Bottoni2025 | Bottoni, Cattaneo, Saçıkara. Teaching "Foundations of Mathematics" with the Lean Theorem Prover. arXiv:2501.03352v3 <https://arxiv.org/pdf/2501.03352> | Read in part (abstract, §1, §4.1, §4.3–5.3) | E20 |
| TranMinh2025 | Tran Minh, Gonnord, Narboux. Proof Assistants for Teaching: a Survey. arXiv:2505.13472 <https://arxiv.org/pdf/2505.13472> | Read in part (abstract, §2 entries, §3 opening, Conclusion) | E20 |
| HannaLarvorYan2024 | Hanna, Larvor, Yan. Using the Proof Assistant Lean in Undergraduate Mathematics Classrooms. ZDM (2024), author version <https://uhra.herts.ac.uk/id/eprint/11109/2/Final_R2_ZDM_Constructing_proofs_Mar29.pdf> | Abstract only (three students; finding not used as a claim) | not used |
| Dosen2003 | Došen. Identity of proofs based on normalization and generality. BSL 9(4) 2003; arXiv:math/0208094v12 <https://arxiv.org/pdf/math/0208094> | Read in part (abstract, §1 opening, §5) | E21 |
| HerasKomendantskaya2014 | Heras, Komendantskaya. Recycling Proof Patterns in Coq: Case Studies. Math. Comput. Sci. 8(1) 2014; arXiv:1301.6039v4 <https://arxiv.org/pdf/1301.6039> | Read in part (abstract, §1) | E21 |
| NaturalProver2022 | Welleck et al. NaturalProver. arXiv:2205.12910 <https://arxiv.org/pdf/2205.12910> | Read in part (human-evaluation setup, App. F) | E21 |

### 7.6 Structures other than a graph

| Key | Source | How read | Used in |
|---|---|---|---|
| FalmagneDoignon2015 | Doignon and Falmagne, Knowledge Spaces and Learning Spaces, arXiv:1511.06757 (2015) <https://arxiv.org/pdf/1511.06757> | Read in part (§§1–6, 11, 13) | E22 |
| Falmagne1990 | Falmagne, Koppen, Villano, Doignon and Johannesen, Introduction to knowledge spaces, Psychological Review 97(2), 201–224 (1990) <https://stat.cmu.edu/~brian/nynke/726-2021/project%20HCI%20Prereqs%20(Elaine,%20Smeet%20&%20Zhou)/2021-02-23/Falmagne90.pdf> | Read in part | E22 |
| Hockemeyer2003 | Hockemeyer, Conlan, Wade and Albert, Applying competence prerequisite structures for eLearning and skill management, J.UCS 9(12) (2003) <https://www.jucs.org/jucs_9_12/applying_competence_prerequisite_structures/Hockemeyer_C.html> | Read in part | E22 |
| HellerEtAl2013 | Heller, Augustin, Hockemeyer, Stefanutti and Albert, Recent developments in CbKST, in Knowledge Spaces (Springer 2013) <https://none> | Search snippet only | not used |
| Gallo1993 | Gallo, Longo, Pallottino and Nguyen, Directed hypergraphs and applications, Discrete Applied Math. 42(2) (1993), third-party copy <https://static.aminer.org/pdf/PDF/000/836/884/directed_hypergraphs_and_applications.pdf> | Read in part | E22 |
| Battiston2020 | Battiston et al., Networks beyond pairwise interactions, arXiv:2006.01764 (2020) <https://arxiv.org/pdf/2006.01764> | Read in part (pp. 1–12) | E22 |
| RabeKohlhase2013 | Rabe and Kohlhase, A scalable module system, arXiv:1105.0548 (2011); Information and Computation version (year recalled) <https://arxiv.org/pdf/1105.0548> | Read in part | section 3 |
| FGT1992 | Farmer, Guttman and Thayer, Little theories, CADE-11 (1992) <https://none> | Recalled, not opened | section 3 |
| Betzendahl2026 | J. Betzendahl, M. Kohlhase, "Modelling Learner Competencies: Does MKM Have an Influence?", CICM 2026 submission <https://kwarc.info/kohlhase/submit/cicm26-learner-model.pdf> | Read in full (excluding references) | section 3 |
| KohlhaseKohlhase2023 | A. Kohlhase and M. Kohlhase, More interactions in ALeA (file named MathUI23) <https://kwarc.info/people/mkohlhase/submit/MathUI23-ALeA.pdf> | Read in part (§§1–3) | section 3 |
| Spoto2010 | Spoto, Stefanutti and Vidotto, KST, FCA and computerized psychological assessment, Behavior Research Methods 42(1) (2010) <https://link.springer.com/content/pdf/10.3758/BRM.42.1.342.pdf> | Read in part | section 3 |
| RuschWille1996 | Rusch and Wille, Knowledge spaces and formal concept analysis (1996) <https://none> | Search snippet only; cited in Spoto2010 | section 3 |
| Nevzorova2014 | Nevzorova, Zhiltsov, Kirillovich and Lipachev, OntoMathPRO ontology, arXiv:1407.4833 (2014) <https://arxiv.org/pdf/1407.4833> | Read in part | section 3 |
| Nevzorova2023 | Nevzorova et al., OntoMathEdu educational ontology: problems of ontological engineering, Pattern Recognition and Image Analysis, author version (2023 per search) <https://kpfu.ru//staff_files/F_903461826/PatRec3_23_authorsvers.pdf> | Read in part (abstract, introduction excerpt, §2 relations and prerequisites, conclusions) | section 3 |
| SpivakKent2012 | Spivak and Kent, Ologs, arXiv:1102.1889v2 (2011) <https://arxiv.org/pdf/1102.1889> | Read in part | section 3 |
| Lamport2012 | Lamport, How to write a 21st century proof (2011, revised Jan 2012) <https://lamport.azurewebsites.net/pubs/proof.pdf> | Read in part | section 3 |
| vanBommel2018 | van Bommel, Mathematical proofs 101, arXiv:1806.06892 <https://arxiv.org/pdf/1806.06892> | Read in part | section 3 |
| Fuller2011 | Fuller, Mejia-Ramos, Weber, Samkoff, Rhoads, Doongaji and Lew, Comprehending Leron's structured proofs, Proc. 14th RUME (2011) <https://not obtained> | Search snippet only | section 3 (flagged) |
| Tricki | Tricki static snapshot (Aug 2020), five pages <https://www.tricki.org/> | Read in part | section 3 |
| Bucur2022 | Bucur, Kuhn, Ceolin and van Ossenbruggen, Nanopublication-based semantic publishing and reviewing, arXiv:2203.01608 (2022) <https://arxiv.org/pdf/2203.01608> | Read in part | section 3 |
| Groth2010 | Groth, Gibson and Velterop, The anatomy of a nanopublication, Inf. Services and Use 30 (2010) <https://doi:10.3233/ISU-2010-0613> | Search snippet only | section 3 |
| Twardy | Twardy, Argument maps improve critical thinking, Teaching Philosophy <https://philarchive.org/archive/TWAAMIv1> | Search snippet only | not used |
| NesbitAdesope2006 | Nesbit and Adesope, Learning with concept and knowledge maps, Rev. Educ. Res. 76(3) (2006) <https://none> | Recalled, not opened (scouting row read) | not used |

## 8. Objections and answers

*To be written after the attack.*

## 9. How this report was made

### 9.1 The run

The session started at 19:42 UTC on 30 November 2026 from `research/wave-1` and worked on `research/formal-knowledge`. It used the Workflow tool (multi-agent mode was on) and ran these agents, each with the session's model:

| Stage | Agents | Workflow run | What each did |
|---|---|---|---|
| Sweep, batch 1 | S1 formal libraries; S2 networks and importance; S5 discovery programs | wf_e6158021-681 | Searched, downloaded and read sources, and wrote notes with verbatim quotes, how each source was read, grades and answers to named questions |
| Sweep, batch 2 | S3 databases, classification and identity; S4 structures other than a graph; S6 matching text to formal statements | wf_3338b7d2-504 | The same |
| Follow-up | F1 a computed check of network rankings against the undergraduate list; F2 checks of the pinned Mathlib, π-Base and the blueprint tool's code; C1 a completeness critic; QM a first mapping of the 62 questions | wf_4b27ff07-2ab | F1 and F2 produced the observations in E4 to E6 and E9; C1's corrections were applied in this draft; QM's table was revised into section 4 |
| Attack | ATTACK_AGENTS | ATTACK_RUN | ATTACK_DESC |

At most three search-heavy agents ran at once, as the brief asked; the follow-up batch of four used one web search between them. The writer (the main session) folded the notes into findings, ran the count of Metamath's library itself, and wrote every section.

### 9.2 Searches, fetches and refusals

The agents ran 73 web searches in standard mode (S1 7, S2 11, S3 14, S4 13, S5 12, S6 15, F1 1, F2 0). None was refused. Fetches that failed are recorded in the agents' notes; the ones that matter are the sources flagged in section 6. In brief: a publisher's anti-bot page blocked one Springer PDF and the PhilArchive copy of Bianchetti and Venturi; every route to the IFLA Library Reference Model's text failed; three attempts at Fuller and others (2014) were reset; the GitHub API refused requests for repositories outside this session's scope (raw files and `git fetch` were used instead); one IJCAI address returned a different paper, which was caught and re-fetched. One follow-up agent called the tool that attaches a GitHub repository, for the public Mathlib repository; the tool attached nothing, since public repositories are readable without it.

### 9.3 Our own counts and computation

- **E9 (F1).** Data: the HuggingFace data set named under MathlibGraphData, revision 8c706461, files `v2/declaration/metrics.csv` (308,129 rows) and `mathlib_edges.csv` (8,436,366 rows; 4,755 self-loops dropped), and `docs/undergrad.yaml` at Mathlib commit 534cf0b8f5267c3f20bf52f932ad5f9834187c35 (resolved by `git fetch` into a fresh bare repository). Join by exact name; universe = declarations with a Mathlib source file (278,423); positives = the 345 distinct listed declarations. AUROC by the Mann–Whitney count with mid-ranks; "within directory" compares each positive only with negatives in the same top-level directory and pools the pairs; 95% intervals from 1,000 bootstrap resamples of the positives only (seed 0). In-degree reproduced the data set's column exactly; PageRank (damping 0.85) reproduced its column and, run to convergence, changed no AUROC by more than 0.001. Generated lemmas were removed by the pattern `\.eq_def$|\.match_\d+|\.injEq$|sizeOf|\.congr_simp$` (7,763 declarations). Ancestors by breadth-first search along "uses" edges. About 0.66 GB was downloaded and deleted afterwards.
- **E1.** Metamath set.mm at commit f4a03f6: provable statements counted by the pattern `label $p`; "ALT" labels by substring; "Proof shortened by" comments and their years by pattern; "Proof modification is discouraged" by string.
- **E3, E5, E6, E15.** Lexical `grep` counts over the pinned Mathlib clone (commit 6ebcce37) with the patterns given in the agents' notes; Stacks references counted by two patterns (593 and 598 lines; about 400 distinct tags).
- **E14, E16.** Counts over the Stacks tags file (HEAD a04446e5), the OEIS keyword search, and π-Base data at commit 3e5220e8.

### 9.4 Cost record

| Item | Value |
|---|---|
| Agent runs | AGENT_RUNS |
| Most at once | MAX_AT_ONCE |
| Approximate subagent tokens | TOKENS |
| Elapsed | ELAPSED |
| Models | MODELS |
| Refused searches | none |
| Failed agents | FAILED |
| Workflow tool | worked; no launch stalled for approval |

### 9.5 Limits

Most sources were read in part. Several key figures rest on single unreviewed preprints written with AI assistance (Li and others 2026; Gangloff 2026). The agents' notes and the downloaded texts live outside the repository and will not survive the session; quotes in this report were checked against them when written. Mathlib was not built: nothing here was compiled, and statements about what Lean computes come from reading its code. No person was studied by this session, and no source studied the fixed audience.
