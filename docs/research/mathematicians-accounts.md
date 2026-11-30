<!-- STATE
Milestone: sweep notes saved (30 November 2026, 21:45 UTC). Sweep and deep read finished: 8 agents, about 2.64 million subagent tokens, 64 minutes, no failures. Session started 20:28 UTC.
Done: brief, vision statement, index, case study (summary, 5.1, the 38 field C questions), scouting 3.1.7, 3.1.9-3.1.11 and section 2 (R) read. Validator and tests pass on the untouched branch. Russian sources (Davidovich 2008, Kovaldji and Kanel-Belov 2015, Neretin 2021) download and extract as legible Cyrillic. ams.org PDFs return 403 to curl; arXiv and author copies work.
Next: draft the report from the notes below, then the attack. Plan was: one workflow, four streams (S1 accounts of understanding and learning; S2 techniques and definition-making; S3 genetic and original-source traditions; S4 problem sheets with defence, and the Moore method), each a sweep then a deep read; then the draft; then the attack (four or five agents); then corrections and a re-check.
Workflow run ids: sweep and deep read wf_65bfe874-4fb (launched 20:45 UTC; script under the session's workflows/scripts; notes written to the session scratchpad notes/S1..S4-final.md, which do not survive the container).
-->

# Field C report

Working notes only. The draft replaces everything below the plan. The four notes files below are the deep readers' final notes, pasted verbatim so a fresh session can resume; their file paths point to a scratchpad that will not survive.

## Plan

**Field.** Field C of the vision statement: mathematicians' own accounts of understanding, and the teaching traditions that formed them. Ticket #16, with the lines the scouting report added.

**Four streams, each mapped to the ticket.**

1. **S1. Accounts of understanding and of learning.** What mathematicians say understanding is and how they came to it: published essays, interviews, advice to students, questionnaires and interview studies of mathematicians. Includes their testimony on leaving a problem and returning to it (scouting 3.1.7), graded as testimony, and the warning that self-report may leave out the decisions (scouting 3.1.9). Bears mainly on H1, H2, H5, H13, H17, H18, H20, H23.
2. **S2. Techniques and the making of definitions.** How mathematicians describe and organise techniques (heuristics, "tricks", principles, wikis and books of techniques) and how they say definitions and conjectures are made and should be practised. Bears mainly on H3, H6, H7, H20 and on the case study's technique questions (Q18, Q19, Q21 to Q23, Q27, Q29, Q30, Q161, Q162).
3. **S3. Genetic and original-source traditions.** Klein, Toeplitz ("genesis, not history"), Freudenthal's guided reinvention and its university descendants, Jahnke's close reading of sources, and primary-source projects in undergraduate proof courses. Two designs kept apart: a cleaned-up genesis used to introduce a definition or theorem, and historical material attached after a unit is learned. Bears on H5, H7, H18.
4. **S4. Problem sheets with defence, and the Moore method.** The Russian problem-sheet tradition (listki, Konstantinov, the Moscow mathematical classes), the correspondence school's use of sheets with a written preface, and the Moore method and its descendants. What practitioners credit to the sheets and what to the conversation; the costs they state; whether comparison studies exist. Bears on H4, H13 to H15, H17 to H20, H22.

**Every stream also reports** what the person opposite the learner does in its material and whether anything stands in for them (for ticket #33), and, for each tradition, whether a university-level comparison or outcome study exists (yes or no, with the searches named). Non-randomised comparisons of course sections are graded as observation. Absences are written "not found by these searches".

**Left out from the start, unless a sweep reaches them at no cost:** the Hungarian tradition (Pósa, KöMaL, Varga); French oral forms (colles, the agrégation lesson); the Oxford and Cambridge tutorial and supervision systems beyond a mention; olympiad training as a whole; Bourbaki as a teaching tradition; German seminar traditions; East Asian traditions; literatures in languages other than English and Russian; observational studies of mathematicians at work (field B); philosophy of explanation and of proof identity (field D).


---

## Working notes S1 (verbatim, to be removed)

# Field C, stream S1: mathematicians' accounts of understanding and learning (final)

Deep-read notes, 30 November 2026. They build on the sweep notes (S1-sweep.md). I re-checked every quote against the extracted text with a script. The quotes held up, apart from extraction artefacts. The sweep's errors were in who said what, in numbers, and in paraphrase; they are listed below. I read three new sources (Hadamard 1945, Liljedahl 2004, Inglis and Alcock 2012) and used 6 web searches. Length is about 5,100 words without the source table, over the target because of added counter-evidence.

- **URLs:** each finding names its sources by key. Section 4 gives the URL for every key.
- **Paths:** sources live under `/tmp/claude-0/-home-user-arche/fa61157e-b587-51dd-86c8-631bb30526bc/scratchpad/src/S1/`. New ones are in `.../src/S1deep/`.
- **Labels:** every read label is for what I read myself.

## 0. Changes from the sweep (finding numbers are the sweep's)

1. **Read labels:** read in full now: Thurston94, MO38639, the three Tao pages, Rota97, BurtonPoME and Quora. PCM, WM11 and W12 are downgraded to "read in part".
2. **F6:** the N = 118 sample was mostly PhD students (65); 90% is for "a primary reason", not "mainly"; Inglis and Alcock 2012 added against.
3. **F15:** "in any reliable way" is M6's remark; M4 and M7 did not assess understanding. LWM12 mainly found agreement, and its 110 included 77 PhD students.
4. **F2:** Suárez-Álvarez's "misled" means "led in a direction different to the one I personally would follow", not led into error. Claim removed.
5. **Section 2:** Thurston asks for "don't think __1, think __2" as a listener; he does not give it.
6. **F15:** Thurston's "I could ask people" is about checking that results are established, not a test of understanding. Dropped as a criterion.
7. **F3:** fast transfer happens "within the subfield". Added counter-evidence on working alone.
8. **F8:** Arnold's "best of all by examples" is about catching calculation errors, not about grounding theory.
9. **F11:** "connectivities" was her own category, covering links both inside and outside mathematics. The claim about women and combative settings is now sourced.
10. **F12 (Sio and Ormerod):** now read in part. The breaks ranged from minutes to hours, not "minutes".
11. **F13:** added Halmos on Moore's students' "handicap", which goes against.
12. **F1 (Thurston):** formalisation erases the differences only "unless great efforts are made".
13. **New:** Hadamard 1945, Liljedahl 2004 and Inglis and Alcock 2012 (read in part). Re-deriving folded into old F13. New F17 (new numbering) on trust.
14. **Hodds:** d = 0.95 is Experiment 1, given immediately. The 20-day result is Experiment 3, a smaller effect.
15. **Renumbering:** old F7 merged into F5; old F8-F17 are now F7-F16.

## 1. Candidate findings

**F1. Understanding is described as many ways of thinking about one idea, absorbed one by one and reconciled over years. It is not a set of equivalent definitions, and much of it is not verbal.**
- **Quotes:**
  - Thurston94 §2 lists seven ways of thinking about the derivative, then a 37th. "This is a list of different ways of thinking about or conceiving of the derivative, rather than a list of different logical definitions. Unless great efforts are made to maintain the tone and flavor of the original human insights, the differences start to evaporate" once they are formalised.
  - He spent effort "digesting and practicing with each, reconciling it with the others", and recalls "coming back to revisit these different concepts later with added meaning". He writes "there is no reason for it ever to stop."
  - Hadamard45 p. 84, on mathematicians in America he asked: "Practically all of them … avoid not only the use of mental words but also … the mental use of algebraic or any other precise signs; … they use vague images."
  - Quora: "You move easily among multiple seemingly very different ways of representing a problem". Also: "you have a large catalogue of connections between concepts", so that if X were false "that would create tensions with other things you know to be true".
- **Read:** Thurston94 and Quora read in full. Hadamard45 read in part.
- **Evidence:** testimony; Hadamard's is an informal inquiry. **Population:** mathematicians.
- **Bears on:** H5, H1 leg 2, H2 (the Quora "catalogue" fits it), Q01, Q02, Q58-Q60.
- **Partly against H1 leg 1:** fluency in a language. Several of these mathematicians say their thinking is largely non-verbal. Language is what they share, not what they think in.
- **For Archē (our inference):**
  - Ways of thinking need a home that is neither a definition nor a proof.
  - Formal units alone will lose them, which is Thurston's "unless great efforts".
- **Limits:**
  - Few authors, and the examples were chosen to make a point.
  - Hadamard does not say how many people he asked.

**F2. One person's image can confuse another. Images form through practice, and a heuristic should come with its limits.**
- **Quotes:**
  - Thurston94 §2: "one person's clear mental image is another person's intimidation".
  - From MO38639:
    - Vognsen: "you also need to teach them about how fuzzy it is and when it starts to break down." He also says "A more calculational proof has the virtue of being self-contained and robustly transmissible."
    - Derbyshire: "the real aim is to provoke the student into developing his own mental pictures". Pictures "must be backed up by precise mathematical understanding".
    - Kim: people resist a viewpoint because they cannot see "How could it possibly be useful to think about these objects in this way?"
    - Thurston (comment): "Usually it's because they have competing mental models where your words are nonsense."
- **Read:** read in full. **Evidence:** testimony. **Population:** mathematicians.
- **Bears on:** Q59, Q60, Q63, Q128, Q141, H5.
- **Against reading H5 as "more explanations are better".**
- **For Archē (our inference):**
  - Q63: a heuristic should carry its breakdown points.
  - Q59: the first explanation depends on the learner's background, which is a reason for the profile to hold more than knowledge (Q128).
  - Q141: Kim's point suggests a "what it is for" role.
  - Derbyshire suggests a library should prompt learners to form their own images, not only supply them.
- **Limits:** anecdote. A search snippet reports an e-Proof study in which added explanation gave poorer retention. It was not read.

**F3. Live, two-way contact is the channel many describe as most efficient. But it works between people who share background, and some learned largely alone.**
- **For:**
  - Thurston94 §3: a proof "can be communicated in a matter of minutes from one person to another within the subfield". One-on-one, "Communication is more likely to be two-way, so that people can concentrate on what needs the most attention."
  - Tao (MO38639): there is "a world of difference between explaining things to a colleague, and explaining things to a close collaborator", because with the latter "one already has a reasonable idea of what the other person's mental model of the problem is."
  - McDuff (PCM): "while one is learning it is vital to interact with others". She looks back on a time when she was "learning mostly by reading, unaware of the essential role played by formulating questions and trying out one's own, perhaps naive, ideas". At that time she was isolated and "too afraid of appearing ignorant to ask".
  - Papanicolaou (Liljedahl04 p. 134): "I get most of my real mathematical input live, from (good) lectures or one-on-one discussions."
- **Against:**
  - Thurston94 §6: "My mathematical education was rather independent and idiosyncratic, where for a number of years I learned things on my own … This has often been a big advantage".
  - McDuff (PCM): "Once one has an understanding of the context, it is often very important and fruitful to work by oneself."
  - Atiyah (PCM): "There is always the need for hard quiet thought on one's own".
- **Read:** Thurston94 and MO read in full. PCM read in part. Liljedahl04 read in part.
- **Evidence:** testimony, plus a questionnaire (Liljedahl). **Population:** mathematicians.
- **Bears on:** H19, H24, P3. The fast channel is live, which bears on P3.
- **For Archē (our inference):**
  - The fast channel depends on a partner who already knows your model. A profile that models the learner is the closest stand-in.
  - Learning alone is not ruled out (Thurston). Isolation plus fear of asking is the case to avoid (McDuff). This argues for H24 earlier, or for some way to ask.
- **Limits:** researchers, not adult self-learners.

**F4. Tao's three stages: the aim is intuition and rigour that call each other up. The stage shows in how errors are repaired.**
- **Quotes (TaoRigour):**
  - Rigour should "destroy bad intuition while clarifying and elevating good intuition".
  - "The ideal state to reach is when every heuristic argument naturally suggests its rigorous counterpart, and vice versa."
  - At the post-rigorous stage, one can convert informal calculations "into a rigorous argument whenever required".
  - Pre-rigorous errors are hard to correct "even when those errors are explicitly pointed out". Rigorous-stage errors "can usually be detected (and often repaired) once they are pointed out".
- **Read:** read in full. **Evidence:** testimony. **Population:** mathematicians.
- **Bears on:** H1 (it has no leg for intuition), H12, Q80, Q108, Q116.
- **For Archē (our inference):**
  - Q108: repairing an error once it is pointed out, and converting a heuristic into a proof on demand, are candidate outside criteria.
  - Q116: what counts as a gap may depend on the stage.
- **Limits:** the stages are asserted, not measured.

**F5. Tao and Halmos give questions that test the understanding of one result, and many of them generate H1's "near neighbours". At the top, a repertoire is a few tricks used deeply.**
- **Quotes:**
  - TaoRelearn:
    - "Can you find alternate proofs? If you know two proofs of the lemma, do you know to what extent the proofs are equivalent? … What themes do the proofs have in common?"
    - "Do you know why each of the hypotheses are necessary? … What are some model examples … When is it a good idea to use the lemma, and when isn't it? … Are there analogues of that lemma in other areas".
  - TaoDumb: "delete a hypothesis, or attempt to strengthen the conclusion … proven by method Y instead".
  - Halmos, as quoted by Tao: "Don't just read it; fight it! Ask your own questions, look for your own examples, discover your own proofs. Is the hypothesis necessary? Is the converse true? What happens in the classical special case? What about the degenerate cases? Where does the proof use the hypothesis?"
  - Rota97, lesson 5: "even the very best, also rely on a few tricks which they use over and over … Even Hilbert had only a few tricks!"
  - Quora: the number of fundamental techniques "is, perhaps surprisingly, pretty small".
- **Read:** Tao, Rota and Quora read in full. Halmos known only from Tao's account.
- **Evidence:** testimony. **Population:** mathematicians.
- **Bears on:** Q113, Q12, Q35, Q80, H1 legs 2 and 3, H3, H20.
- **For Archē (our inference):**
  - Q113: each question is a machine-applicable operator for generating neighbours. Examples: drop a hypothesis, strengthen the conclusion, take the converse, take the special or degenerate case, swap the method, find an analogue.
  - Q12: Tao's "to what extent the proofs are equivalent" is exactly the open question.
  - H20's "widen their repertoire" may matter less than knowing where a few machines apply.
- **Limits:** advice; not shown to improve learning.

**F6. Mathematicians say they read proofs for ideas and methods, check with examples, and lean on the source. Observation partly contradicts this.**
- **WM11 (nine interviews):**
  - "all nine participants indicated that understanding did not solely consist of knowing how each step followed logically".
  - M8: "One level of understanding is knowing the logic … A different level … is seeing the big idea".
  - M1: "you steal good ideas out of good proofs."
  - All nine said they use examples. Only two said they trust a journal without checking.
- **MW14 (N = 118: 65 PhD students, 19 postdocs, 33 faculty, 1 non-response):**
  - 90% agreed that "a primary reason" for reading is to find methods.
  - 74% sometimes do not check published proofs.
  - 72% are commonly convinced by a reputable journal.
  - The authors' caution: "this might not be indicative of what mathematicians actually do."
- **Against (Inglis12, eye-tracking):**
  - 12 mathematicians and 18 first-year undergraduates validated short proofs.
  - "we found no evidence that either mathematicians or undergraduates engage in zooming out", despite "mathematicians' introspective reports".
  - Mathematicians made "nearly 50% more between-line saccades" (shifts of the eyes from one line to another), mostly between consecutive lines. That means they spent more effort on implicit steps.
- **Read:** all read in part. **Evidence:** observation (interviews, a questionnaire, an eye-tracking comparison). **Population:** mathematicians and doctoral students; first-year undergraduates in Inglis12.
- **Bears on:** H3, H6, P4, P6, Q35.
- **For Archē (our inference):** techniques deserve units, since experts mine proofs for them. Learners will lean on visible content states (P4) as experts lean on journals.
- **Limits:**
  - Inglis12 tests skimming during validation of undergraduate-level proofs only. It does not refute reading for methods.
  - Pointer: observation studies belong to field B.

**F7. Examples ground the theory, and a personal stock of them is built over years.**
- **Quotes:**
  - Atiyah (PCM): "it is essential to be able to test general results by applying them to simple examples. Over the years I have built up a large array of such examples". He also notes "Grothendieck eschewed examples".
  - McDuff (PCM): "often one sees further by starting with the simplest questions and examples".
  - McDuff (Liljedahl04 p. 127): "Now I need to work out examples, specific instances of the new ideas to feel that I have any real understanding."
  - Arnold97 uses examples for error control: "if one does not control oneself (best of all by examples), then after some ten pages half of all the signs in formulae will be wrong".
- **Read:** read in part. **Evidence:** testimony. **Population:** mathematicians.
- **Bears on:** H4. **For Archē (our inference):** example units, and an edge from an example to the cases it generalises to.

**F8. Arnold: an unmotivated definition cannot be understood. Teach the motivated one and show the axioms as its properties.**
- **Quotes (Arnold97):**
  - "It is impossible to understand an unmotivated definition".
  - On determinants: "If determinants are defined otherwise, then any sensible person will forever hate all the determinants".
  - On groups: "The so-called 'axioms' are in fact just (obvious) properties of groups of transformations."
- **Read:** read in part. **Evidence:** testimony (a polemic). **Population:** mathematicians.
- **Bears on:** Q02, H7.
- **Against making Mathlib's definition the learner's first one.**
- **Limits:** a polemic, and no opposing view was read.

**F9. A proof is kept by its organising idea and regenerated, not recited. What one re-creates is harder to forget.**
- **Quotes:**
  - Poincare08 §I: when the order of an argument is grasped intuitively, steps are not forgotten. Repeating a learned argument, "je le réinvente moi-même, à mesure que je le répète" ("I reinvent it myself as I repeat it"). He hedges that this may be "une illusion". The OCR interleaves the words here, so the phrase is reconstructed.
  - McDuff (Liljedahl04 p. 127): "Anything one creates oneself is much more immediate and real and so harder to forget."
  - Thurston (MO comment): "my thinking has usually rounded off too many corners, so my understanding is much fuzzier."
- **Read:** read in part / in full. **Evidence:** testimony. **Population:** mathematicians.
- **Bears on:** Q82, H13, H23. Supports protecting the ability to regenerate.
- **For Archē (our inference):** review a proof by asking the learner to rebuild it from its idea.
- **Limits:** introspection. Field A should test it.

**F10. Burton's 70 interviews: near-universal agreement only on "connectivities". Wide spread on aesthetics and intuition. Nobody said how their intuition was trained.**
- **Content (paraphrased; the working paper asks not to be quoted):**
  - Views on aesthetics and intuition ran from unimportant to crucial.
  - Near-universal agreement came only on connections, both inside mathematics and outside it, including links to applications.
- **BurtonAbs (FLM 1999):** intuition "was seen by most … as a necessary component … Yet none of them offered any comments on whether, and how, they themselves had had their intuitions nurtured". Some "considered intuition as something you either had or did not have."
- **Read:** BurtonPoME read in full. BurtonAbs read in part. The ESM paper was not read.
- **Evidence:** observation (interviews). **Population:** mathematicians (35 women, 35 men, 22 UK and Irish universities).
- **Bears on:** H1 leg 2, H2, H17, P6.
- **Limits:** "connectivities" was Burton's own category, so the interviews were framed by it.

**F11. Incubation testimony is consistent, but always after hard work. Its sudden certainty is often false, and the mechanism is disputed.**
- **Testimony:**
  - Poincare08 §III: work is fruitful only if "précédé, et … suivi d'une période de travail conscient" (preceded and followed by a period of conscious work). The feeling of certainty "nous trompe, sans pour cela être moins vif" (deceives us, without being any less vivid).
  - Wiles: walks while "allowing the sub-conscious to work on you". Breakthroughs "couldn't exist without … the many months of stumbling around in the dark".
  - Hadamard45 p. 9: he abandons a problem to resume it later, "which I always recommend to beginners who consult me".
- **Against:**
  - Hadamard45 pp. 35-37: "rules about such matters are not necessarily invariable ones". The rest and forgetting hypotheses "can be admitted in some cases".
  - Liljedahl04 pp. 123-126:
    - Huber: "if it presented a ready-made 'solution', it often was quite wrong".
    - Donoho: "I would not valorize something simply because there was a 'flash'."
  - SO09: a meta-analysis of 117 effect sizes found "a positive incubation effect" and "Longer preparation periods gave a greater incubation effect". The tasks were puzzles and creative tasks, and breaks ran from minutes to hours.
- **Read:** all read in part. **Evidence:** testimony; meta-analysis of controlled lab studies. **Population:** mathematicians (25 of 150 prominent ones, self-selected, in Liljedahl); adult lab participants.
- **Bears on:** Q52, H18, and the first fixed point (a flash of certainty is a feeling, not understanding).
- **For Archē (our inference):** parking a problem and returning to it (Q52) has support. A felt solution needs checking.
- **Limits:** no study in university mathematics.

**F12. Finding things for oneself, and re-deriving others' results, is the commonest learning practice described. The tradition most built on it also used competition and isolation.**
- **Liljedahl04 pp. 127-129:**
  - Faltings: "I usually try whether I can find my own proofs for the assertions before I dig into their details".
  - Connor (a pseudonym): "in order to 'understand', I have to (re)create".
  - Kleitman's procedure: "by first reading enough to find out what the author is trying to accomplish, and then put the paper down and try to think out an approach of your own … after thinking for a certain amount of time, one should go back to the paper and find a clue from it, and try again with this clue. This process can be iterated".
  - Huber: develop an idea "for, say, two months, and only then check whether the results are known".
- **Hadamard45 p. 11 (his account of the Enseignement Mathématique replies):** most "prefer, when studying any previous work, to think it out and rediscover it by themselves". Drach instead wants "the very form in which discoveries have appeared to their authors".
- **PCM:** Atiyah re-proves things during lectures: "much better than passively following another person's reasoning."
- **Moore (HalmosMoore):**
  - Moore would "challenge the class to discover", and said "let's skip Theorem 1 and come back to it later". He insisted "you mustn't let anything wrong get past you", and "encouraged competition. Do not read, do not collaborate".
  - **Against the method:** "Most of his students inherited his failings as well as his virtues … only the greatest … could overcome the handicap of being a Moore student".
- **Burton:** many participants, women especially, resisted the competitive culture (paraphrase).
- **Read:** HalmosMoore read in full. The others read in part.
- **Evidence:** testimony; questionnaire (Liljedahl). **Population:** mathematicians.
- **Bears on:** H18, Q52, P1.
  - The Moore tradition goes against P1. Burton supports P1.
- **For Archē (our inference):** Kleitman's procedure is a ready protocol for Q52: try, then take one graded clue from the text, then retry. It gives a stopping rule and a measure (clues needed).
- **Limits:**
  - These are research mathematicians, a selected group.
  - Hadamard's view of the enquête is second-hand.

**F13. The shortest modern proofs hide how anyone found them.**
- Sarnak (PCM): the treatment evolves "toward the one that contains the 'shortest proofs.' Unfortunately, these are often in a form that causes the new student to ponder, 'How did anyone think of this?'". "By going back to the original sources one can usually see the subject evolving naturally".
- Drach agrees (F12). Thurston (MO) prefers "a story that gives the idea context and meaning … rather than the history of how you stumbled on the idea."
- **Read:** read in part / in full. **Evidence:** testimony. **Population:** mathematicians.
- **Bears on:** H8 and Q141. **Goes against H8 taken alone:** shorter is not always better to learn from. A "how one would find it" role is needed.

**F14. Mathematicians say they lack good tests of a student's understanding. Expert judgement is not a clean outside criterion.**
- **W12 (nine interviewed):**
  - Five would test by adapting a proof to a similar theorem (√3 after √2). M3: "it's not very robust … that's the minimal level of understanding and that's the one we like to test".
  - M6: reproducing a proof "doesn't necessarily indicate understanding … And not in any reliable way".
  - M4 and M7 did not evaluate understanding.
  - Weber: the literature "does not provide adequate assessment instruments … at the university level".
- **LWM12:**
  - Overall "a high degree of agreement" on revisions.
  - On one added justification, 37% judged that it improved the proof and "a nearly equal number" that it made it worse, "because they do not agree on what would be obvious to a generic student".
  - Judgements "did not vary as a function of their experience". The 110 were 20 faculty, 13 postdocs and 77 PhD students.
- **Inglis12:** a proof called "The Real Thing" in earlier literature "was judged to be invalid by 5 out of the 12 mathematicians".
- **Thurston94 §3:** professors give "tests that are much easier than the material 'covered'… on a scale that requires little understanding".
- **Read:** read in part. **Evidence:** observation. **Population:** mathematicians as teachers; doctoral students.
- **Bears on:** Q108, Q116, Q80, field G.
- **For Archē (our inference):** the candidate outside criteria are:
  - repair an error once it is pointed out (F4);
  - convert a heuristic into a proof (F4);
  - tell "at a glance, without calculation" (Vognsen's normal-subgroup test);
  - transfer to an unseen theorem;
  - rebuild a proof from its idea (F9).

  For Q116: the standard for gaps needs calibrating on learners, since experts disagree.
- **Limits:** small US samples. Pointer for field G: Mejía-Ramos et al. 2012 (not read).

**F15. Accounts leave out failures, false heuristics and private images. Observation contradicts some of them.**
- Thurston (MO question): "mathematicians often have unspoken thought processes guiding their work". In a comment: "my awareness is very weak".
- fedja lists twelve real steps and says why most were dropped: "Some steps … are actually false … There is no point in telling anyone where and how I failed".
- Tao's analogies (he solved one problem by "rolling around on the floor with my eyes closed"): "none of these analogies show up in my published papers".
- Hadamard45 p. 10: the enquête never asked about failures, and most replies came "from alleged mathematicians whose names are now completely unknown".
- Inglis12: "relying solely upon mathematicians' introspective accounts of their own practice may not lead to a valid understanding of that practice."
- **Counter-voice:** Kalai: "I do not see much difference between the way I think about things and the way I talk or write about them."
- **Read:** as above. **Evidence:** testimony about testimony; observation (Inglis12).
- **Bears on:** Q148, and the weight of this whole stream.
- **For Archē (our inference):** a learner's own failed attempts are what publication discards. Keeping them (Q148) is cheap. fedja's twelve-step record is a model of what to keep.

**F16. Inquiry-based learning has a university-level comparison, but it is not controlled.**
- Laursen et al. 2014 (L14) studied "over 100 course sections at four universities", with 902 students surveyed after the course.
  - "student outcomes are improved in IBL courses relative to traditionally taught courses, as assessed by general measures".
  - "IBL eliminates a sizable gender gap".
  - Later grades were "as good or better". This comes from separate samples (Kogan and Laursen 2013), and is known only from L14's account.
- **Read:** read in part. **Evidence:** observation (a non-randomised comparison of course sections). **Population:** undergraduates.
- **Limits:**
  - The main measure was self-reported gains (SALG), with no content test.
  - The instructors chose themselves.
  - The sections were collaborative, unlike Moore's.

**F17. (New) Researchers use results they have not checked routinely. This goes against H15's "trust is a rare exception", if Archē is meant to mirror practice.**
- Thurston94 §4: "You look at other papers in the field, and you see what facts they quote without proof … You don't necessarily have to read the full papers". Yet "There were published theorems that were generally known to be false".
- Quora: "taking certain calculations or arguments you don't understand as 'black boxes', and considering their implications anyway."
- MW14: 72% are commonly convinced by a reputable journal.
- **Read:** read in full / in part. **Evidence:** testimony; questionnaire. **Population:** mathematicians (MW14's sample was mostly doctoral students).
- **Bears on:** H15, Q39, P4.
- **For Archē (our inference):**
  - Black-boxing may be a skill to learn, not only a debt.
  - Thurston's false published theorems are a reason for P4's visible states.
- **Limits:** this describes research practice. Whether learners should do the same is our inference.

## 2. The person opposite the learner

**What the other person does:**
- **Chooses and sizes problems.**
  - Sarnak: the mentor's role is "more like that of a coach".
  - Moore stated the theorems and decided when to skip.
- **Knows your model and adapts.** Tao on close collaborators; Thurston's "two-way".
- **Exposes competing models.** Thurston: "It requires some excavation of the old before you can embrace the new." As a listener, he asks for "explicit instructions 'don't think __1, think __2', and why".
- **Catches errors.**
  - Moore's peers.
  - Atiyah: "Try out your first draft on a colleague".
  - Wiles repaired his proof with Taylor (NOVA's account).
- **Keeps excitement alive.** Thurston: mathematicians "have trouble staying excited about a subject … unless they have colleagues who share their excitement".

**Stand-ins in this material:**
- Tao's and Halmos's question lists (F5).
- Kleitman's clue-by-clue reading (F12).
- Re-proving during lectures (Atiyah) and anticipating the author (Bollobás).
- Rewriting a definition in one's own words and comparing (Bannon).
- Explaining without a blackboard (Connor, in Liljedahl).
- Asking oneself "What did I really find?" (Bombieri) or "what does this argument really mean" (Deligne).
- Putting work aside and rereading "with a fresh mind" (Atiyah).
- Keeping a dozen problems in mind (Feynman, via Rota).

**Controlled evidence for one stand-in (HAI14, self-explanation training):**
- Experiment 1: 76 undergraduates, randomised; comprehension d = 0.95 on an immediate test.
- Experiment 3: a 15-minute booklet given in a first-year lecture. The effect was smaller (ηp² = .054). It held on a test 20 days later, with no condition × time interaction.

**No stand-in found:** two roles have none in this material: someone who catches your errors, and an adaptive channel that knows your model. Our inference: under P3, a library built in advance cannot answer "don't think X" when X is the learner's own thought. This is a question for field H.

## 3. University-level comparison or outcome studies

| Practice | Study? | Searches |
|---|---|---|
| Self-explanation while reading proofs | **Yes, randomised** (HAI14) | sweep: "Hodds Alcock Inglis 2014 self-explanation …" |
| Inquiry-based learning | **Yes, not randomised** (L14) | sweep: "Laursen Hassi Kogan Weston 2014 …" |
| Strict Moore method | **No** controlled or outcome study found. A Coppin and Mahavier chapter evaluating it is known from a search snippet only. | "Moore method outcomes study students comparison …" |
| Multiple proofs or explanations of one result | **No** comprehension study found. The snippets point to Komatsu et al. 2018 (students appraise several proofs) and an e-Proof retention result, both unread. | "study undergraduates multiple proofs of the same theorem comprehension experiment university mathematics" |
| Incubation | **No** for university mathematics. Lab meta-analysis (SO09). Liljedahl's undergraduate chapter is about prospective elementary teachers' recalled insights, not outcomes. | sweep searches; "Liljedahl 'AHA! experiences' …" |
| Reading for methods; testing understanding; good teaching proofs | **No.** Self-report and surveys only, plus Inglis12 (observation). | sweep's Weber/Lai searches; "Inglis Alcock 2012 …" |
| Re-deriving others' work; reading originals; relearning a field | **No** study found. Not searched separately; the nearest are the self-explanation and inquiry-based learning rows. Flag for fields A, B and D. | none separate |

## 4. Source table

| Key | Citation | URL | Read label (mine) | File | Relied on |
|---|---|---|---|---|---|
| Thurston94 | W. P. Thurston, "On proof and progress in mathematics", Bull. AMS 30(2), 1994 | arxiv.org/abs/math/9404236 | read in full | S1/thurston1994.txt | yes |
| MO38639 | Thurston, "Thinking and Explaining", MathOverflow 38639 (2010), all answers | mathoverflow.net/questions/38639 | read in full (question, 23 answers, Thurston's comments) | S1/mo38639.txt, mo_ac.json | yes |
| TaoRigour | Tao, "There's more to mathematics than rigour and proofs" | terrytao.wordpress.com/career-advice/theres-more-to-mathematics-than-rigour-and-proofs/ | read in full | S1/tao_rigour.txt | yes |
| TaoRelearn | Tao, "Learn and relearn your field" | terrytao.wordpress.com/career-advice/learn-and-relearn-your-field/ | read in full | S1/tao_relearn.txt | yes |
| TaoDumb | Tao, "Ask yourself dumb questions – and answer them!" | terrytao.wordpress.com/career-advice/ask-yourself-dumb-questions-and-answer-them/ | read in full | S1/tao_dumb.txt | yes |
| Tao07 | Tao, "What is good mathematics?", arXiv math/0702396 | arxiv.org/abs/math/0702396 | read in part (Szemerédi passage) | S1/tao2007.txt | lightly: four proofs, understanding "still incomplete" (H5) |
| PCM | Atiyah, Bollobás, Connes, McDuff, Sarnak, "Advice to a young mathematician", Princeton Companion VIII.6 (2008) | cmps-people.ok.ubc.ca/bauschke/atiyah.pdf | read in part (passages around each quote) | S1/advice_pcm_flow.txt | yes |
| Rota97 | Rota, "Ten lessons I wish I had been taught", Notices AMS 44(1), 1997 | gwern.net/doc/math/1996-04-20-rota-tenlessonsiwishihadbeentaught.html | read in full | S1/rota_gwern.txt | yes |
| Arnold97 | Arnold, "On teaching mathematics" (1997 talk) | karlin.mff.cuni.cz/~spurny/doc/articles/arnold.htm | read in part | S1/arnold_karlin.txt | yes |
| Poincare08 | Poincaré, "L'invention mathématique" (1908) | cahier-de-prepa.fr/pcsi-lafayette/download?id=207 | read in part (§§I, III) | S1/poincare_flow.txt | yes |
| Wiles | Wiles, NOVA interview | pbs.org/wgbh/nova/proof/wiles.html | read in part | S1/wiles_nova.txt | yes |
| HalmosMoore | Halmos on Moore, extract from *I want to be a mathematician* (1985), MacTutor | mathshistory.st-andrews.ac.uk/Extras/Halmos_Moore_method/ | read in full (extract) | S1/halmos_moore.txt | yes |
| HalmosFight | Halmos epigraph | in TaoDumb | known only from Tao's account | none | as quoted |
| Quora | Anonymous, "What is it like to understand advanced mathematics?" (2013 printout) | marktomforde.com/academic/gradstudents/images/understanding-advanced-math.pdf | read in full (the answer; the PDF holds pp. 1-5 of a 16-page printout) | S1/quora_tomforde.txt | yes |
| BurtonPoME | Burton, "Epistemology, philosophy and pedagogy of mathematics" (working paper) | exeter.ac.uk/research/groups/education/pmej/pome12/article1.htm | read in full | S1/burton_exeter.txt | yes (paraphrased) |
| BurtonAbs | MacTutor, "Fourteen papers by Leone Burton" (ESM 37, 1998-99; FLM 19, 1999) | mathshistory.st-andrews.ac.uk/Extras/Burton_papers/ | read in part | S1/burton_papers.txt | yes |
| WM11 | Weber and Mejía-Ramos, ESM 76 (2011) | sites.math.rutgers.edu/~jpmejia/files/Weber_Mejia_(2011ESM).pdf | read in part | S1/wm2011_flow.txt | yes |
| MW14 | Mejía-Ramos and Weber, ESM 85 (2014), survey | sites.math.rutgers.edu/~jpmejia/files/ | read in part (abstract, background, method, Table 2, discussion) | S1/mw2014_flow.txt | yes |
| W12 | Weber, IJMEST 2012 | sites.math.rutgers.edu/~jpmejia/files/Weber_(2012IJMEST).pdf | read in part | S1/w2012_flow.txt | yes |
| LWM12 | Lai, Weber and Mejía-Ramos, 2012 (Cognition and Instruction per a search snippet) | sites.math.rutgers.edu/~jpmejia/files/LaiMejiaWeber.pdf | read in part | S1/lai_flow.txt | yes |
| HAI14 | Hodds, Alcock and Inglis, JRME 45 (2014) | mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf | read in part (abstract, Experiments 1 and 3) | S1/hodds_flow.txt | yes |
| SO09 | Sio and Ormerod, Psych. Bull. 135 (2009) | gwern.net/doc/psychology/writing/2009-sio.pdf | read in part (abstract, coding, tables) | S1/sio_flow.txt | yes |
| L14 | Laursen et al., JRME 45(4) (2014) | colorado.edu/eer/sites/default/files/2024-09/LaursenIBLbenefits2014authorMS.pdf | read in part | S1/laursen_flow.txt | yes |
| Hadamard45 | Hadamard, *An Essay on the Psychology of Invention in the Mathematical Field* (Princeton 1945; Dover printing) | inp.nsk.su/~silagadz/Hadamard_Essay.pdf | read in part (pp. 9-11, 35-37, 84; Appendix II opening), checked in layout mode | S1deep/hadamard.txt | yes |
| Liljedahl04 | Liljedahl, *The AHA! experience* (PhD thesis, Simon Fraser University, 2004), ch. 6 | summit.sfu.ca/_flysystem/fedora/sfu_migrate/8597/b35246595.pdf | read in part (ch. 6 pp. 90-136; ch. 5 participants) | S1deep/liljedahl.txt | yes |
| Inglis12 | Inglis and Alcock, "Expert and novice approaches to reading mathematical proofs", JRME 43(4) (2012) | mjinglis.github.io/files/JRME_EyeMovements.pdf | read in part (abstract, review, participants, conclusions) | S1deep/inglis2012.txt | yes |
| Kirschner06 | Kirschner, Sweller and Clark, Educ. Psychologist 41(2) (2006) | (no copy obtained) | search snippet only | none | no; pointer to field A |

## 5. Failed leads, refusals, owner fetches

**Leads partly wrong:**
- Burton's ESM paper is 1998-99, vol. 37, pp. 121-143.
- The "mathematicians" in MW14 and LWM12 were mostly doctoral students.

**Downloads that failed:**
- **Gowers, "The two cultures":** curl to dpmms.cam.ac.uk returned status 000 even with the CA bundle; the sweep had a TLS failure and a WebFetch 503. Only Gowers's MathOverflow answer was read.
- **Kirschner et al. 2006:** the USC copy returned 000, and core.ac.uk returned HTTP 403 (an HTML page from the site, not the proxy).

**No proxy policy refusals.**

**Not read; flag for the owner to fetch:**
- Burton 1998-99 (ESM 37) and her 2004 book.
- The Enseignement Mathématique enquête volumes (1905-1908). I have only Poincaré's footnote and Hadamard's account of them.
- Littlewood, "The mathematician's art of work".
- Gowers's essays.
- Kirschner et al. 2006, the strongest counter-case against learning by discovery (field A).
- The Coppin and Mahavier chapter on the Moore method.
- Liljedahl's 2005 IJMEST article.
- Mejía-Ramos et al. 2012 (field G).

**Owner note:** the Burton working paper says "please do not quote", so it is paraphrased here. Liljedahl's "Connor" is a pseudonym.


---

## Working notes S2 (verbatim, to be removed)

# Field C, stream S2: techniques and the making of definitions (deep-read final notes)

Length: about 5,800 words including the source table and URLs, so over the 4,500-word target; the overrun is mostly quotes added so claims can be checked. Sources are under /tmp/claude-0/-home-user-arche/fa61157e-b587-51dd-86c8-631bb30526bc/scratchpad/src/S2/ (new ones in src/S2/deep/). The sweep ran 19 standard searches. I ran 8 more, all standard. Every quote below was checked against the extracted text. Formulas were lost when the Tricki and Gowers pages were extracted, so paraphrases of formulas are mine.

## 0. What I changed from the sweep notes, and why

- **Quotes.** All the sweep's quotes are in the texts. Line breaks and curly apostrophes caused some false misses; there are no wording errors.
- **F2.** Added Schoenfeld 1992's own warning against cue-to-procedure schemata (MS p. 51) and the Begle quote (MS p. 52). Both cut against reading F2 as "add a cue and drill it". The claim that split strategies can be learned rests on Schoenfeld 1985a, which nobody has read. I downgraded the Wilson/Smith claim: Schoenfeld 1979 calls Wilson's results *more optimistic* than Smith's (p. 174), while 1992 groups the two together.
- **F3.** Corrected a detail. Both groups heard a prompt every 5 minutes; only the heuristics group heard "and look over the list of strategies". Added Schoenfeld's 1979 statement that without these warnings many heuristics-group solutions "would have gone unsolved". Added Rohrer & Taylor 2007, a new controlled study of undergraduates that supports withholding which method applies.
- **F4.** "Prerequisites" comes from Tao's seed template. The Tricki guidelines require only examples plus clear sectioning. "Failures have a place" was softened: failed-method articles are listed among "other types" that "should be possible to fit" into the standard frame.
- **F6.** Added a source the sweep missed: in the 2007 comments Gowers judges the open-cover proof and the sequence proof "essentially the same", calling the difference "compactness window-dressing". This bears directly on Q21. I also found that the Tricki's compactness split was a page-management step: Gowers moved Ben Green's text out when the page "is now a navigation page". It was not a ruling on sameness.
- **F7.** Added Sisask's 2010 activity figures, Gowers's remark that "needs more examples" flags drew no examples, and Kowalski's "like writing a short survey paper". Added that Gowers 2025 aims at AI training data, and that a March 2026 talk abstract calls the prototype "very preliminary". The sweep's index count (about 225) conflicts with Sisask's "about 300 articles" (2010); this is noted, not resolved.
- **F9.** Downgraded. Alcock & Weber 2005 is about two *approaches* (referential, syntactic), not about leaning on techniques. Rota's lesson defends Erdős's research output. Tao's warning concerns fields, not individuals.
- **F12.** Corrected an overstatement. The text does not show "two strong mathematicians revised their verdict". Tao says he "can't quite reconstruct" his earlier view and that the four proofs touch the same object "in different ways". Gowers adds two tests the sweep missed: sameness "at the top level" but not "at a lower level", and the same "irreducible core" of work.
- **New F16.** Gowers 2025 says mathematicians' own accounts of where an idea came from are unreliable. This bears on every self-report in field C.
- **Leads.** Larsen & Zandieh 2008: the page conflict is resolved (ESM 67, 205–216, per the publisher's page). Weber & Alcock 2004 exists (ESM 56(3), 209–234), known only from a citation.

## 1. Candidate findings

**F1. No collection builder gives a rule for which moves get an entry. The Tricki's grain ran from "very specific" to "the totality of all mathematical problems" and allowed a "cluster" per article.**
- Quotes:
  - Tricki Guidelines: a core article is "about a specific mathematical technique, or cluster of closely related techniques". Merge if techniques "do not deserve articles to themselves". Split if each "takes a long time to explain and can be illustrated with several examples".
  - "What is a Tricki article allowed to be about?": the class "can range from the very specific (e.g. solving simultaneous linear equations) to the very general (e.g. the totality of all mathematical problems)".
  - Schoenfeld 1979: "subgoals is, in fact, merely a convenient label for a whole class of related but different skills" (p. 183).
  - Tao 2008 files several near-relatives inside the tensor-power entry: "Technically, this is not an application of the tensor power trick... but it is certainly in a similar spirit" (Example 3; similar wording in Examples 6 and 8).
  - Pólya's "A method is a device which you use twice" is a saying of the legendary professor (p. 208). Pólya adds: "you can learn something from this traditional mathematics professor". It is a joke he half-endorses, not a rule.
- Read labels: Tricki pages read in full; Schoenfeld 1979 read in full; Tao 2008 post read in full; Pólya read in part.
- Evidence: expert testimony; one small controlled study.
- Population: mathematicians; 7 undergraduates.
- Bears on Q18 (blocking), Q21 and H3. It goes AGAINST H3 read as "every move": no builder made every move an entry, and entries had fuzzy edges.
- For Archē (our inference): Q18 needs an owner ruling. The only test practice offers is "long to explain, several examples". Entries may need a "near relatives, same spirit" slot.
- Limits: few builders; none states a selection procedure.

**F2. Heuristics stated generally are descriptive. Splitting them into cue-bearing strategies is the proposed fix, but a cue drilled as a rule kills the heuristic.**
- Schoenfeld 1992 (MS p. 53): Pólya's characterisations "were descriptive rather than prescriptive". They lacked "the amount of detail that would enable people who were not already familiar with the strategies to be able to implement them".
- His example splits "special cases" by cue (MS pp. 54–55): "an integer parameter n"; "roots of polynomials" leads to "easily factorable polynomials"; recursively built sequences lead to initial values 0 and 1. He adds: "one could find a dozen more. This is the case for almost all of Pólya's strategies." The passage is "taken from pp. 288-290 of Schoenfeld (1987)" (footnote 5).
- The learnability claim rests on "see, e.g., Schoenfeld, 1985a", which is not read.
- Evidence against, from the same text:
  - MS p. 51 warns that schemata "in crude form -- 'when you see these features in a problem, use this procedure' -- may produce surface manifestations of competent behavior", which may be "error-prone and easily forgotten".
  - MS p. 56: drilled strategies "are no longer heuristics in Pólya's sense; they are mere algorithms".
  - Begle, quoted at MS p. 52: strategies are "both problem- and student-specific".
- Schoenfeld 1979: 7 volunteers; 4 randomly assigned to heuristics. "All four... outscored all three who did not... p < .05" (p. 180; by permutation, 1/35). Confounds:
  - the list was "placed conspicuously in front of them";
  - the heuristics group practised one strategy per session, the control order was "scrambled";
  - the extra prompt at the 5-minute warnings;
  - results for two of the five strategies were "inconclusive" (p. 183).
- Wilson 1967 and Smith 1973 found no transfer in Schoenfeld's 1992 account (MS p. 52). Schoenfeld's 1979 account differs: Smith's results were "less optimistic in a sense than those in Wilson" (p. 174). Both are known only through Schoenfeld; their populations are unstated.
- Read labels: Schoenfeld 1979 read in full; Schoenfeld 1992 read in part (MS pp. 51–66).
- Evidence: one tiny controlled study; review and testimony.
- Population: undergraduates; others unstated.
- Bears on Q19, Q22, Q162 and H3.
- For Archē (our inference): an entry needs a cue saying when the technique applies. Practice must keep the cue a judgement, not a trigger, or the entry becomes an algorithm.

**F3. Knowing a technique is not choosing it. Choosing improves when practice hides which technique applies.**
- Schoenfeld 1979 (pp. 183–185):
  - "the fact that a student knows how to use a strategy is no guarantee whatsoever that the student will indeed use it";
  - "Were it not for the 5-minute warning... a number of the posttest problems solved by the heuristics group would have gone unsolved";
  - students "must be taught not only how to use the strategies, but when".
- Schoenfeld 1992:
  - On routine exercises "the problem context in that case tells the students which techniques to use" (MS p. 61).
  - In "more than a hundred" tapes of "college and high school students", "roughly sixty percent" of attempts were "read, make a decision quickly, and pursue that direction come hell or high water" (MS p. 61).
  - After his course, "fewer than 20%" of attempts were like that (MS p. 64).
  - Coaching with three questions; "the better part of a semester is necessary" (MS p. 63).
- New source, Rohrer & Taylor 2007, Experiment 2. 18 undergraduates (University of South Florida) learned four volume formulas and practised them blocked or mixed.
  - "mixed practice requires that students learn... which procedure is appropriate".
  - Practice scores: blocked 89%, mixed 60%. Test a week later: "Mixers (63%...) far greater than... Blockers (20%...)", d = 1.34.
  - Errors were almost all a failure to recall "the correct formula for each problem".
- Read labels: Schoenfeld read in full / in part; Rohrer & Taylor read in part (abstract, Introduction on blocked vs mixed, Experiment 2).
- Evidence: a controlled study (RT07); pre/post observation with no control group (Schoenfeld's course).
- Population: undergraduates; mixed college and high-school students for the 60%.
- Bears on Q22, Q29, H20 and H3. It goes AGAINST any reading of H3 in which seeing "where else" a technique is used is enough.
- For Archē (our inference): practice must mix techniques and withhold the label. The three questions can be asked by the interface without live AI (P3).
- Limits:
  - RT07 is formula selection, not proof technique; n = 18; 15 dropped out.
  - Schoenfeld's course data come from the designer, with no control group.

**F4. Tricki entries followed a loose template: a command title, a quick description, discussion mixed with labelled examples, and a parent link. Prerequisites appear in Tao's seed article.**
- "What is the Tricki?" first planned "a brief summary... in a highly memorable sentence or two; a general discussion... and a collection of examples". It then found "examples and general discussion were often best mixed".
- The Guidelines' only firm rules: "a reasonable number of examples" and sectioning that shows "which parts... are giving examples and which are general discussion". Pages below a navigation page link back under "Parent article". Titles that are "commands" are preferred; "Applications of the Jordan-Hölder theorem" is to be avoided.
- Tao 2008 uses the fields Title, Quick description, General discussion, Prerequisites ("Advanced undergraduate analysis..."), Examples 1–9, and Further reading.
- Failed methods: articles on "methods of proof that might be expected to work... but in fact do not" are listed as an "other type". The page says "it should be possible to fit such articles squarely into the standard Tricki framework".
- Read labels: Tricki pages read in full; Tao 2008 post read in full.
- Evidence: expert testimony.
- Population: mathematicians.
- Bears on Q162 (option a, loose schema), Q155, Q30 and H3.
- For Archē (our inference): there is precedent for summary/cue, discussion, examples, prerequisites, parent and failures. There is none for an "outline of steps" slot.

**F5. Above techniques, the Tricki put problem-type navigation pages and "How to use X" pages. It called choosing among techniques a higher-level technique.**
- "What is the Tricki?": a classifying page "is itself putting forward a kind of higher-level technique". Planned tags for "general problem types" ("Prove–there exists–group–such that").
- The top page "What kind of problem am I trying to solve?" lists 14 classes.
- "How to use mathematical concepts and statements": "a huge difference between being familiar with a theorem and knowing how to use it".
- The Bolzano–Weierstrass article: "there are certain signs to look out for".
- Gowers 2010 wanted to go from "easily identifiable features of your problem... to ever more specific Tricki pages".
- Against: Xamuel (comment, 2010): "you almost have to already know what trick you need before you can search for it". He proposed instead "articles for individual problems... [that] would link to the pages for the techniques used in the solution". That is H3's design. Isett proposed textbook proofs that link out to the trick.
- Read labels: read in full.
- Evidence: expert testimony plus readers' comments.
- Population: mathematicians; other: blog commenters.
- Bears on Q22 (b, c), Q19, H4 and H3. Tricki needed page kinds beyond technique pages.

**F6. The open-cover and sequence compactness arguments: Gowers judges them one idea in two packagings, while the Tricki's compactness pages carry only the sequence route.**
- Gowers, comment on his 2007 post (4 Oct):
  - The bounded-function proofs by subsequences and by finite covers are "essentially the same". "the basic fact one uses in both proofs is the same: that every [point] is contained in an interval in which [f] is bounded. The rest of the proof is somehow standard compactness window-dressing: if you want to prove it by contradiction, you use Bolzano-Weierstrass, and if you want to prove it 'forwards' then you use Heine-Borel."
  - Limit he names: "this can't be completely correct, because there are compact topological spaces that fail to be sequentially compact... safe as long as we stick to subsets of [R^n]".
  - The next day he resolves a puzzle about the distance example by finding the same "key fact" in both.
- Tricki "How to use compactness" has three children: subsequences and diagonalization; discretization; attaining bounds. None is a finite-subcover technique. Bolzano–Weierstrass sits elsewhere, under "How to use mathematical concepts and statements". It files the nested-intersection result (its Example 3) under the sequence route and lists three tips:
  - look for a "For every... there exists" statement with a monotone property (formula lost in extraction);
  - "use sequence-based definitions";
  - "consider trying to prove the contrapositive".
- The attains-bounds page is "basically written by Ben Green". Gowers moved it from "How to use compactness, which is now a navigation page" (comment, 15 Apr 2009).
- Read labels: Gowers 2007 post read in full, comments read in part; Tricki pages read in full.
- Evidence: expert testimony.
- Population: mathematicians.
- Bears on Q21 (supports option b, one technique with two packagings, for subsets of R^n), H6, Q70 and Q22.
- For Archē (our inference): Gowers's test, the same key fact with the rest "window-dressing", is a usable sameness test. It holds only in a stated range (metric spaces), so a "same technique" verdict must carry its range. A library's page boundaries are not evidence of sameness.

**F7. The Tricki stalled from cost per article, contributor motivation and the difficulty of finding examples. Very few registered users wrote.**
- Gowers 2010 post (read in full):
  - "writing a good Tricki article takes a bit of work... it is not high enough for the site to have taken off";
  - "people are in general much more motivated to complete a task that feels as though it is well over 50% done";
  - remedies he floats: "some kind of reputation system"; "restricting itself to one or two technique-heavy areas".
- Comments:
  - Sisask: about 770 registered; "something like 30 users have created articles and something like 70 users have edited"; "about 300 articles... only two were created in 2010".
  - Gowers: "This article needs more examples" flags "[don't] seem to have encouraged people to supply those examples". On generalisation: "if I try to think of a good example my mind goes a bit blank". His MathOverflow harvest attempt hit "a near duplicate".
  - Kowalski: writing his one article "was more like writing a short survey paper". He is "certainly against reputation systems".
  - Tao: "O(N^2)" versus "O(N)" opportunities.
  - Kalai: "unrealistic... for one or few people to push the tricki beyond the critical point".
- The site is now "a static snapshot... Aug 2020". Sisask gives an archive at tricki.sisask.com.
- Gowers 2025 plans a paid moderator team and "around 1000 entries by two years from now". The database is meant as AI training data. The Newton Institute abstract (31 Mar 2026) calls the prototype "very preliminary and lacks many features". It also says unmotivated proofs are "a problem both for human mathematicians wanting to learn how to do research and for AI systems".
- Read labels: read in full (comments read in full on the 2010 post).
- Evidence: expert testimony plus usage counts.
- Population: mathematicians.
- Bears on H3, H8, P9, P1 and Q49. Volunteer-written technique libraries stall. Examples are the scarce input, and "needs more" flags do not draw them. Among practitioners, reputation systems were proposed and also rejected (bears on P1).
- For Archē (our inference): budget for examples as the costly part. Machine harvesting of candidate examples followed by review (P3, P4) is the obvious thing to test.
- Limits: one site; the 2010 numbers are an insider's rough counts.

**F8. Naming: technique libraries exist because techniques lack names. The Tricki chose command titles and unsigned articles. A formal naming scheme was proposed and not adopted.**
- Quotes:
  - Gowers 2010: Wikipedia covers "things with names"; "what if it doesn't occur to you that discrete Fourier analysis is what you need".
  - Snider (undergraduate): "I am interested in learning different tricks and techniques... but I don't know their names!"
  - Tao 2008: "articles are not intended to be permanently authored or signed by any single contributor".
  - A commenter on Tao 2008 proposed to "'impose' the official name", with a catchy name, a species-like "technical name", a serial number and tags (WHERE, FROM, TO, USES...). The Tricki as built used command titles instead (F4).
- Read labels: read in full.
- Evidence: expert testimony plus learner comments.
- Population: mathematicians; other: blog commenters.
- Bears on Q30 options (a) and (d). There is no evidence on what a home-made name costs a learner.

**F9 (downgraded). Strong mathematicians are said to rely on a few tricks; no source here says this is a fault in a learner.**
- Rota, lesson 5: "even the very best, also rely on a few tricks which they use over and over... Even Hilbert had only a few tricks!" This is said in defence of Erdős, about Hilbert's invariant-theory papers.
- Tao 2007 §1: "different mathematicians tend to excel in different mathematical styles". His warning is about a field pursuing "only one or two" qualities.
- Alcock & Weber 2005 (two cases from 11 interviews):
  - "consistently referential" versus "consistently syntactic" approaches;
  - "more productive to help Brad describe his examples formally than to reject the examples";
  - "allow Carla to keep using her syntactic strategy as a first approach";
  - both have "an underdeveloped notion of how to use examples and syntax together".
- Read labels: read in full; Tao in part.
- Evidence: expert testimony (Rota's is about others' work); observation of 2 undergraduates.
- Bears on H20 and Q29. Weak evidence against Q29 option (c), pushing against a preference. AW05 concerns proof *approaches*, not techniques, so it bears on H20 only by analogy.

**F10. Moves for making definitions and conjectures are named by mathematicians. Practice formats exist; none is tested.**
- Gowers 2025 (read in full):
  - generalisation and specialisation "(as emphasized by Polya)";
  - "Perhaps we don't see why a hypothesis is helpful, so we see whether the result holds if we drop that hypothesis";
  - a generalisation "should be purely logical — for example, dropping a hypothesis is fine but replacing the hypothesis '[f] is twice differentiable' by '[f] is upper semicontinuous' is not";
  - interface: "the user cannot type in data". This is meant to stop "rabbits out of hats" in an AI dataset; it is not a learner format.
- Edwards & Ward 2004 (read in part):
  - mathematical definitions are "stipulated" and "create usage, indeed create concepts";
  - activities "formulating definitions in the same way that practicing mathematicians do": when SAS fails on the sphere, students "look for the special case... a 'small triangle'". This was in a geometry course for majors intending to teach;
  - "Investigating the effectiveness of these suggestions could be the basis for future research" (§5). Their data come from a group-theory course of 14 students, 8 interviewed.
- Tricki accepts motivation for "definitions that look unguessable in advance" if presented as helping to "use that definition to solve problems".
- Tao (quoted on the nLab page, read in full) classifies conditions in definitions as "closed", "open" and "hybrid": "one often has to have two classes for a single concept".
- Larsen & Zandieh 2008 (abstract only): Lakatos's methods ("monster barring", "proof-analysis" in the keywords) are used as "design heuristics" for guided reinvention in an abstract-algebra class. It reports an episode, not outcomes.
- Bears on H7, Q27 and Q23. Mathematicians name these moves, which supports H7. No outcome evidence was found.
- For Archē (our inference): "drop a hypothesis and test", "restrict the definition until the theorem holds" and "closed, open or hybrid condition" are candidate units. A no-typing interface could give judge-free production (better than Q27 option c), but nobody has tested it with learners.

**F11. Judge-free forms can measure refutation at scale. Students often accept a repaired statement as a refutation.**
- Alcock & Attridge 2023: a real analysis course at a UK university, about two thirds first-years; 173 responses in week 3.
  - On the reciprocal item, "only 3% had initially given a corrected statement alone: 31% nevertheless judged the corrected statement better".
  - 69% evaluated both the counterexample and the corrected statement as valid (Table 2).
  - "Large majorities evaluated corrected statements as valid, and substantial minorities judged them better" (Discussion).
  - Limit: the instruction "might be read as implicitly condoning responses of both types".
  - Better conditional-inference scores predicted normative choices.
- Read label: read in part (abstract, introduction, Method, Results, Discussion).
- Evidence: correlational observation.
- Population: undergraduates.
- Bears on Q27, Q07, H7 and H22.
- For Archē (our inference): if "change one word and repair" is a conjecture move, items must also test that a repair is not a refutation.

**F12. Sameness of proofs: mathematicians offer several tests, and sameness can hold at one level and fail at another.**
- Gowers 2007:
  - "there are fairly standard methods for converting one proof into another"; his example is induction versus minimal counterexample;
  - "is 'essential equivalence' really an equivalence relation"; "Could one attach an invariant to a proof";
  - he judges proofs 2–4 of the irrationality of √2 the same and proof 1 different.
- Tao's comments:
  - four approaches, "semantic, syntactic, algorithmic, and conceptual". Semantic compares "the largest set of models to which proof A 'naturally' generalises". Syntactic declares a "base theory" obvious to "isolate the few remaining non-obvious steps". Conceptual "looks harder to formalise".
  - On √2 he "can't quite reconstruct" his earlier view and says "all four proofs touch in some way or another on [the same matrix], but in different ways".
- Gowers later:
  - a proof "the same at the top level... but different at a lower level";
  - same "'irreducible core' of work".
- Read label: post read in full; comments read in part (Tao 4 Oct ×2; Gowers 4–5 Oct).
- Evidence: expert testimony.
- Population: mathematicians.
- Bears on Q12, H6 and H9. The sweep's "revised their verdict" is not supported. Field D owns the philosophy.
- For Archē (our inference): a sameness record needs a level ("top-level idea" versus "construction") and a range.

**F13. What a further proof offers: conviction, a glance-proof, or an idea worth explaining.**
- Pólya:
  - "we prefer conviction by two different proofs... Can you see it at a glance?" (p. 15);
  - "Two proofs are better than one" (p. 62);
  - "no problem whatever is completely exhausted".
- Gowers 2025: an entry may be "such a routine argument that no idea really needs to have its origin explained", so moderators check entries.
- Tao 2007 §1 warns against "a field which... continually presents shorter, simpler, and more elegant proofs... but which does not generate any truly original and new results" (hypothetical, about fields).
- Bears on Q122 (close to option c, with human moderators) and H8, H5.

**F14. Where moves are ordered, it is by attractiveness at the moment of choice, not by learning order.**
- Ganesalingam & Gowers 2013:
  - "Move types are ranked in order of attractiveness or priority";
  - "We chose the move types... by examining our own reactions to many different problems" (§2.1);
  - the order is deletion, tidying, applying, suspension (§2.4). These are low-level moves for routine problems.
- Pólya: operations "listed in the order in which they are most likely to occur".
- The Tricki's "Prerequisites" names background, not techniques.
- Bears on Q161: mild support for option (d), earlier techniques as advice rather than gates.

**F15. "Where else": Pólya makes finding other uses the learner's job. The one controlled study tagged solutions with the strategy.**
- Pólya, "Looking back": "The teacher should encourage the students to imagine cases in which they could utilize again the procedure used... Can you use the result, or the method, for some other problem?"; "One of the first and foremost duties of the teacher is not to give... the impression that mathematical problems have little connection with each other" (pp. 15–16).
- Schoenfeld 1979:
  - overlays "indicated where the strategy had been used";
  - taped cue: "When we see an integer parameter, we should calculate the values";
  - conclusion: "we should label them explicitly".
- Tricki commenters proposed proof or problem pages that link out to techniques (F5).
- Bears on H3. It supports showing where else a technique is used. It partly goes AGAINST "so no learner has to think of asking": for Pólya, the asking is itself the practice.
- For Archē (our inference): prompt the learner to guess first, then reveal the list.

**F16. Mathematicians' own accounts of where an idea came from are unreliable, says a mathematician building a database of them.**
- Gowers 2025:
  - "It can be very hard to remember where an idea came from, even a few seconds after one has had it — in that respect it is like a dream";
  - "Often an idea will seem fairly obvious to one person but not to another";
  - a free account "could end up being a bit too much about the person".
- His remedy is moves constrained by an interface, with "obvious" judged by whether an LLM suggests it early.
- Read label: read in full.
- Evidence: expert testimony.
- Population: mathematicians.
- Bears on all of field C's self-report, on H7 and on Q123.
- For Archē (our inference): motivations for definitions and techniques should be authored as reconstructions under explicit move rules, not collected as memoir.

## 2. The person opposite the learner

- **Pólya.** The teacher helps "not too much and not too little", with questions "that could have occurred to the student himself". The list is "equally useful to the problem-solver who works by himself". The goal is a student able "to put to himself the right question in the right moment". The list stands in for the teacher.
- **Schoenfeld.** A "roving consultant" asks: what are you doing, why, and how does it help. Students come to "defend themselves... by discussing the answers... in advance"; this takes most of a semester. Burkhardt, quoted there, says the teacher must "perceive the implications of the students' different approaches" and "decide when to intervene", often "not knowing". In 1979, a tape and a printed list stood in. The 5-minute warning did real work.
- **Tricki.** Written articles stand in for the blackboard. Commenters doubted this:
  - Graviton: "the amount of information that a written article can transfer is very small";
  - Royle: one article "reflects one viewpoint";
  - Grabowski: one learns tricks "mainly from discussing with other people";
  - but John: "Reading a tricki article is the next best thing after listening to an expert".
- **Gowers 2025.** The interface offers only "obvious" moves; paid moderators judge entries; an LLM proposes the moves and "a human in the loop" catches errors.
- **Alcock & Weber.** The teacher builds the link between a student's examples and formal syntax.
- **What could stand in, for learners without a teacher (our inference):** a question list; periodic interface prompts (tested only as a confounded part of Schoenfeld 1979); mixed practice that withholds the label (RT07); a move-constrained interface. None has been tested with adults learning alone.

## 3. University-level comparison or outcome studies

- **Pólya-style heuristics.** Yes, tiny: Schoenfeld 1979 (randomised, n = 7). No transfer according to Wilson and Smith, as reported by Schoenfeld, inconsistently. Searches: Schoenfeld 1992, 1987 and 1982 (sweep); a review of heuristic instruction at university (mine; found only school-level and dissertation studies, none read).
- **Metacognitive control.** Pre/post only (Schoenfeld's course). No control group in what was read.
- **Choosing a method (interleaving).** Yes: Rohrer & Taylor 2007, randomised, 18 undergraduates. The material was formulas, not proofs. Search: one.
- **Technique wikis.** No evaluation exists in the sources. Only Sisask's usage counts.
- **Lakatos-style guided reinvention.** Larsen & Zandieh 2008 is an episode analysis (abstract only). No outcome study read. Searches: two (sweep), one (mine).
- **Defining activities.** None. Edwards & Ward say theirs are untested. Zandieh & Rasmussen 2010 is a framework (not read). Searches: three (sweep), one (mine).
- **Gowers's motivated-proof moves.** None; the prototype is "very preliminary" (March 2026). Search: one.
- **Refutation and conjecture repair.** Alcock & Attridge 2023 measures only.
- **Mason, Burton & Stacey; Zeitz; Engel.** None found; books not read.

## 4. Source table

Local paths are relative to src/S2/.

| Key | Citation | URL | Read label | Local file | Relied on |
|---|---|---|---|---|---|
| Polya45 | Pólya, How to Solve It (OCR, edition unstated) | archive.org/details/polya-how-to-solve-it | read in part (Part I §§1–5, 13–14; entries cited) | polya-htsi.txt | yes |
| Sch79 | Schoenfeld 1979, JRME 10(3), 173–187 | ime.usp.br/~alpereir/cursosdosemestre/resprob/schoenfeld_heuristics_79.pdf | read in full | schoenfeld1979.txt | yes |
| Sch92 | Schoenfeld 1992, Learning to think mathematically (manuscript pages) | jwilson.coe.uga.edu/emat7050/Schoenfeld_MathThinking.pdf | read in part (MS pp. 51–66) | schoenfeld1992.txt | yes |
| RT07 | Rohrer & Taylor 2007, Instructional Science 35, 481–498 | gwern.net/doc/psychology/spaced-repetition/2007-rohrer.pdf | read in part (abstract; Introduction, blocked vs mixed; Exp. 2) | deep/rohrer2007.txt | yes |
| TrickiWhat | Tricki: What is the Tricki?; Guidelines; What is a Tricki article allowed to be about? | tricki.org/tricki/whatis, /guidelines, /what | read in full | tricki-whatis.txt, tricki-guidelines.txt, tricki-what.txt | yes |
| TrickiNav | Tricki: What kind of problem; How to use concepts; How to use compactness; Bolzano–Weierstrass; attains bounds | tricki.org/article/... | read in full | tricki-*.txt | yes |
| Tao08 | Tao, Tricks Wiki article: The tensor power trick, 25 Aug 2008 | terrytao.wordpress.com/2008/08/25/tricks-wiki-article-the-tensor-product-trick/ | post read in full; comments read in part | tao-trickswiki-2008.txt | yes |
| Gow10 | Gowers, Is the Tricki dead?, 24 Sep 2010, with comments | gowers.wordpress.com/2010/09/24/is-the-tricki-dead/ | read in full (post and comments) | gowers-tricki-dead.txt | yes |
| Gow07 | Gowers, When are two proofs essentially the same?, 4 Oct 2007 | gowers.wordpress.com/2007/10/04/when-are-two-proofs-essentially-the-same/ | post read in full; comments read in part | gowers-twoproofs.txt | yes |
| Gow25 | Gowers, Creating a database of motivated proofs, 22 Sep 2025 | gowers.wordpress.com/2025/09/22/creating-a-database-of-motivated-proofs/ | post read in full; comments not read | gowers-motivated-db.txt | yes |
| INI26 | Gowers, Towards a database of motivated proofs, talk abstract, Newton Institute, 31 Mar 2026 | talks.cam.ac.uk/talk/index/245707/ | read in full (abstract) | deep/talk245707.html | yes |
| GG13 | Ganesalingam & Gowers, arXiv:1309.4501v1 | arxiv.org/pdf/1309.4501v1 | read in part (§§1, 2.1–2.4, 3) | gg2013.txt | yes |
| Rota96 | Rota, Ten lessons I wish I had been taught (1996; gwern copy) | gwern.net/doc/math/1996-04-20-rota-tenlessonsiwishihadbeentaught.html | read in full | rota-tenlessons.txt | yes |
| Tao07 | Tao, What is good mathematics?, arXiv math/0702396 | arxiv.org/pdf/math/0702396 | read in part (§1) | tao-goodmath.txt | yes |
| AW05 | Alcock & Weber 2005, PME29 vol. 2, 33–40 | maths.tcd.ie/EMIS/proceedings/PME29/PME29RRPapers/PME29Vol2AlcockWeber.pdf | read in full | alcock-weber-pme29.txt | yes |
| AA23 | Alcock & Attridge, IJRUME 11 (2025), 25–54; online 2023 | link.springer.com/content/pdf/10.1007/s40753-023-00220-4.pdf | read in part (see F11) | refutations2023.txt | yes |
| EW04 | Edwards & Ward 2004, AMM 111(5), 411–424 | ir.library.oregonstate.edu/downloads/2j62s5487 | read in part (§§2, 3, 5, 6) | edwards-ward2004.txt | yes |
| nLab | Corfield, Two Cultures (nLab page quoting Tao) | ncatlab.org/davidcorfield/show/Two+Cultures | read in full | ncatlab-twocultures.txt | minor |
| MacT | MacTutor, Gowers quotations | mathshistory.st-andrews.ac.uk/Biographies/Gowers/quotations/ | read in full | mactutor-gowers.txt | minor |
| LZ08 | Larsen & Zandieh 2008, ESM 67(3), 205–216 | doi.org/10.1007/s10649-007-9106-0 | abstract only (publisher page) | deep/lz08.pdf (HTML) | minor |
| Gow00 | Gowers, The two cultures of mathematics (2000; Gaceta RSME 2004 per a search snippet) | dpmms.cam.ac.uk/~wtg10/2cultures.pdf | known only from another source's account | none | no; flag for owner |
| WA04 | Weber & Alcock 2004, ESM 56(3), 209–234 | — | known only from another source's account (AW05 reference list) | none | no; flag |
| ZR10 | Zandieh & Rasmussen 2010, JMB 29, 57–75 | doi 10.1016/j.jmathb.2010.01.001 | search snippet only | none | no |
| Lester13 | Lester 2013, Mathematics Enthusiast 10(1), 245–278 | scholarworks.umt.edu/tme/vol10/iss1/12 | search snippet only | none | no |
| MBS82 / Zeitz | Mason, Burton & Stacey 1982; Zeitz | — | search snippet only | none | no |

Gowers, "Announcing an automatic theorem proving project" (2022) was read by the sweep and is minor. The Tricki index count was used only in F7.

## 5. Failed leads, refused fetches, and unverified items

- **Gowers, The two cultures.** dpmms.cam.ac.uk resets the connection (curl: "Recv failure: Connection reset by peer"). A Scribd copy exists and was not tried. **The owner should fetch this**; it is the key text for Q19.
- **Lester 2013.** ScholarWorks and core.ac.uk returned HTTP 403.
- **Zandieh & Rasmussen 2010.** A retry of the eScholarship PDF was refused by the session's permission classifier. I did not try to get around it. The Kobiela 2012 Vanderbilt thesis was not fetched for the same reason.
- **Larsen & Zandieh 2008.** The Springer PDF URL returns the paywalled landing page. Abstract and page range only.
- **Weber & Alcock 2004.** No free copy was found. It exists per AW05's reference list.
- **Sweep's earlier blocks** (not retried): web.archive.org; golem.ph.utexas.edu; eprints.soton.ac.uk (Komatsu & Jones); dspace.lboro.ac.uk; archive.org lending-only books (Mason, Burton & Stacey; Zeitz; Pólya, Mathematics and Plausible Reasoning).
- **Unverified lead content.** Mason, Burton & Stacey "written for a learner working alone" is not verified. Schoenfeld 1985 and 1987 were not read; 1987 is known through 1992's footnote. Engel, Mathematical Discovery and Lakatos were not attempted.
- **Discrepancies to resolve.**
  - Tricki size: about 225 index links (snapshot) against "about 300 articles" (Sisask, 2010).
  - Schoenfeld's two accounts of Wilson 1967.
  - Gowers 2025 names an Astera grant for the main project and Renaissance Philanthropies for the database; the 2026 abstract names "Renaissance Philanthropies and XTX Markets".


---

## Working notes S3 (verbatim, to be removed)

# S3 final: genetic and original-source traditions (field C)

Deep reader's notes. All files are in /tmp/claude-0/-home-user-arche/fa61157e-b587-51dd-86c8-631bb30526bc/scratchpad/src/S3/. I re-read every source the sweep relied on and checked each quote against the extracted text. I ran 7 WebSearch queries (standard mode) and 1 WebFetch. None was refused by policy; two fetches failed (section 6). The notes run to about 5,800 words, counting the source table and its URLs, which is over the 4,500 asked for.

## 0. What I changed from the sweep, and why

- **F1.** The quotes and numbers hold. Corrections:
  - The figure 2.86 is the mean for pupils who rated ordinary maths 3 or 4. It is not the mean for pupils who "like mathematics very much".
  - The text does not say which of 66.4 and 61.1 is the control group. Control 66.4 is inferred from "nearly no change within the control group".
  - Added: the author also designed the rival arm and favours the hermeneutic approach (allegiance risk), and the teachers declined the offered training.
  - The "lost practice" confound is weaker than the sweep implied, because the hermeneutic arm also gave up lesson time and did better.
- **F2.**
  - The sweep's "attitude gain limited to interested pupils" applies to one outcome only: the item "made them think about mathematics".
  - The two Glaubitz texts disagree about who liked the hermeneutic unit. The plenary says nearly half of the pupils who liked ordinary teaching very much liked it less. This matters for Archē's audience.
  - Added: the experimental group's prior mark was already slightly better (3.16 against 3.29).
- **F3.** Added Fried and Jahnke's point that even the indirect method makes historical claims, and their example of history setting the route order (the definite integral first). Added reported parallels between history and learners (Jankvist's account) as the best support for diagnosis use.
- **F6.** Numbers confirmed. Added the IO differential-equations results: no difference on routine items, better on conceptual items, better conceptual retention after one year. I found them in an author's own summary, not in the 2005 paper. Added confounds: the curriculum changed as well as the method, and the comparison group for abstract algebra came from other institutions.
- **F7 corrected.** Each pair of students had one ten-week teaching experiment; there were two experiments in all. The abstract gives no contact hours and does not say who the students were.
- **F8.** The "midwife" sentence is about the Socratic method, in which "the student's own activity is a fiction" and the stated aim is a *feeling* of insight. That aim conflicts with Archē's fixed aim. Added.
- **New F16.** Barbin warns that a historical route reworked for teaching can itself become the inversion it was meant to cure. She judges one such calculus reconstruction "not more efficient than the classical calculus". This counts against design A1.
- **F13.** Added the Oberwolfach report's warning about scaling up and about enthusiast teachers.
- **F14.** I read the NSF project-outcomes reports in full. The research topics they name are worldviews, meta-discursive rules and challenges. No comparison of content achievement is named. The Executive Summary is still unread.
- **F15.** Added a failed search for any meta-analysis.
- Removed the sweep's "§" numbers where the PDF has none, and used page numbers instead.

## Designs (unchanged from the sweep, kept strictly apart)

- **A1.** A cleaned-up historical genesis used to introduce a topic: Klein, Toeplitz "direct", Bressoud.
- **A1-ind.** History used only by the designer, to diagnose where learners will stall (Toeplitz "indirect").
- **A2.** Guided reinvention from learners' informal reasoning: Freudenthal, RME, US inquiry-oriented (IO) courses. History is at most a design heuristic.
- **B.** An original source read after the modern unit is learned (Jahnke's hermeneutic approach).
- **C.** Sources as the learner's first reading, guided by tasks: TRIUMPHS, Pengelley. Glaubitz's "genetic" arm sits between A1 and C, because pupils read the sources themselves.

The only university outcome data found is A2 data.

## 1. Candidate findings

**F1. In the one comparison found, introducing a topic through original sources in historical order did worse than conventional teaching.**
- Quotes (Glaubitz plenary):
  - "In six of them the students read the original sources, in the remaining three lessons they learnt about the modern solution method" (§2.3). The modern formula came in lesson 7 of 9 (Table 1).
  - "175 students in 6 classes with 6 teachers from 3 different schools" (§2.3).
  - "The historical teaching according to the genetic approach was a complete failure" (§2.3).
  - The group "performed significantly worse. 66.4 versus 61.1". Six weeks later "the difference has even increased and amounts to about half a grade" (§2.4).
  - A pupil: "You never knew the important from the unimportant, as you did not know where it all should lead to" (§2.4).
  - The author's explanation: the old methods "did not find any anchor in their previous knowledge" (§2.4).
  - The teachers "were offered special training. However, none of them made use of it" (§2.3).
- URL: https://bibnum.publimath.fr/ACF/ACF11033.pdf. Read in full.
- Evidence: observation (a non-randomised comparison of whole classes). Population: school pupils (German, 9th grade by the companion paper). No test statistics or allocation rule are printed.
- Bears on: H7, H14, H18, Q52, Q59, Q141. It goes against opening a unit with its history before the modern form is held.
- Limits:
  - One topic and one author, who designed both arms and favours the rival hermeneutic approach (our inference from his framing and his joint 2003 paper with Jahnke).
  - Pupils "who are rather interested in 'normal' maths" averaged only 2.86 of 4 for the unit. The author still concludes "If at all, the genetic approach is better suited for students who like mathematics very much" (§2.4).
  - Self-chosen adult learners were never studied.

**F2. Reading a source after a conventional introduction (B) went with better test marks than conventional teaching, in the same programme.**
- Design quotes:
  - B is "applied only to subject-matters that students are already familiar with … First, the students have a quite conventional introduction … No history is involved until the second step" (plenary §3.1).
  - Glaubitz 2011: "260 9th-graders in ten classes from six schools"; "The experimental and the control group comprised 172 and 88 pupils" (pp. 377–378).
- Results (Glaubitz 2011, Table 2: mean German marks, 1 is best):
  - Experimental classes: 3.16 before, 2.89 at test 1, 3.04 at test 2.
  - Control classes: 3.29 before, 3.30 at test 1, 3.59 at test 2.
  - "In every experimental class the effect upon memory was significantly better than in any control class" (p. 379).
  - 56% against 5% said the unit "made them think about mathematics", and "the positive effect was rather limited to pupils who are interested in mathematics anyway" (p. 379).
- Conflicting account of who liked it. The plenary (§3.3) says "nearly half the students who like regular teaching very much did not like the hermeneutical teaching just the same. Rather their liking values dropped from 4 to 3 or even to 2". The 2011 paper says pupils with a positive attitude "were significantly more appreciative" (p. 379). The plenary gives the sample as 250, the 2011 paper as 260.
- Supporting testimony from the Oberwolfach report (school pupils):
  - Jahnke on a grade-11 class reading Bernoulli after they "knew the concepts of limit and derivative": it "proved a viable means for obtaining a better understanding" (pp. 1313–1314).
  - Van Maanen's one-day source project: "much more research needs to be done" (p. 1316).
- URLs: https://bibnum.publimath.fr/ACF/ACF08036.pdf and ACF11033. Both read in full. https://ems.press/content/serial-article-files/46052, read in part.
- Evidence: observation (non-randomised; whole classes, 7 against 3); school pupils. No p-values are printed. "Significantly" is the author's word.
- Bears on: H5, Q59, Q122.
- For Archē (our inference): an original text or proof is admissible as an attachment read after a modern proof is held, not as a way in.
- Limits:
  - Glaubitz cites van Gulik-Gulikers 2005 (several hundred Dutch pupils), which "could not confirm the general hypothesis", and whose pupils "experienced tremendous discomfort with the original sources" (2011, pp. 374, 380). I know that study only from his account.
  - The conflicting liking data mean an intrinsically interested audience may find the history detour less welcome, not more.

**F3. Toeplitz split his method into a "direct" part, which shows history to learners, and an "indirect" part, which uses history to diagnose difficulties. The split does not free the indirect part from historical claims.**
- Quotes (Fried & Jahnke):
  - The indirect method is "didactic diagnosis and therapy on the basis of historical analyses, where these historical analyses serve only to turn one's attention in the right direction", and "does not necessarily mean that history itself must be brought into the classroom" (p. 187).
  - Example of history setting the order: since the definite integral came first historically, "the study of the calculus for modern students ought to begin with the definite integral" (p. 187).
  - Critique: judgments made "via the 'indirect genetic approach' … must, nevertheless, have some status as history … parallelism is a symmetric relation" (p. 190).
- Bressoud: "We should expect our students to encounter difficulties at precisely those points at which the contemporaries of Weierstrass, Cantor, and Lebesgue had balked" (preface, p. xi).
- Reported parallels, from Jankvist 2007's account (pp. 88, 93): prospective primary teachers in a guided-research class "were unwilling to accept variance as the 'natural' measure of dispersion over the more intuitive mean absolute deviation in much the same way as this was the case in history". Harper 1987 and Sfard 1995 are cited for algebra. Population: other: prospective primary school teachers; school children (Harper).
- URLs: https://bibnum.publimath.fr/ACF/ACF15016.pdf, read in full. Jankvist 2007, read in part. Bressoud front matter, read in part.
- Evidence: expert testimony; observation (a classroom observation, known from another source's account).
- Bears on: H16, H18, Q52, Q141, P3.
- For Archē (our inference):
  - History spent when a unit is made, to predict stalls and rival forms, fits P3.
  - It still makes historical claims, which need sources (P6, Q132).

**F4. The genetic tradition rests on the biogenetic "law", which critics rejected from the start.**
- Klein's text is about putting set theory before pupils "too early". He brings "forward the biogenetic fundamental law … instruction in mathematics, as well as in everything else, should follow this law, at least in general" (Klein 1932, p. 268; read in part).
- Pringsheim's reply (as quoted by Fried & Jahnke, p. 187): the principle "needs an examination from case to case"; his counter-principle holds "as long as he is not shown a better way". Fried & Jahnke date it 1897; Glaubitz dates it 1898.
- Glaubitz: Haeckel's "questionable theory of recapitulation" (2011, p. 375).
- Freudenthal (as quoted by Barbin, p. 21): "we have not yet understood the past well enough to really give them this chance to recapitulate it".
- Gravemeijer & Terwel: reinvention "can also be inspired by informal solution procedures" (p. 786). History is not needed for A2.
- Evidence: testimony.
- Bears on: H14, H16. History gives a case-by-case hint about route order, not a rule (our inference).

**F5. A genesis story distorts history, and the distortion reaches the learner as fact.**
- Fried & Jahnke:
  - Toeplitz "does not hesitate to make historical pronouncements as if they were indisputable facts", for example "Barrow possessed differential and integral calculus in its entirety".
  - The history/genesis distinction "is ultimately therefore an artificial one" (p. 190).
- Fried 2001's abstract (quoted in Nooney, p. 1):
  - The commitment to modern mathematics "forces one either to trivialize history or to distort it".
  - Resolutions: "'radical separation'" and "'radical accommodation'".
- Nooney's objection: Fried does not justify that educators' commitment to modern mathematics is "exclusive" or "unavoidable" (p. 2).
- URLs: ACF15016, read in full. https://openjournals.libs.uga.edu/tme/article/download/1839/1747, read in part. Fried 2001: abstract only, via Nooney.
- Evidence: testimony.
- Bears on: Q132, P6, H11.
- For Archē (our inference):
  - A historical claim inside a unit needs a cited historian's source.
  - Archē's aim is understanding, not service teaching, so Nooney's objection applies. Fried's dilemma may bind Archē less, but the risk of distortion remains.

**F6. Guided reinvention / IO (A2) has university outcome data. It is non-randomised and mixed.**
- Reinholz et al. 2022, Table 3 (raw scores out of 100):
  - Differential equations, all students: 55.0 (n = 230) against 49.0 (n = 111), t(339) = 3.2.
  - Abstract algebra, all students: 44.4 (n = 139) against 41.4 (n = 374), t(511) = 1.5, not significant.
  - Women in algebra: 35.7 against 39.6, not significant. Men: 50.4 against 42.9 (p = .007).
  - Comparison groups: the algebra comparison is "374 students across 33 institutions" from the instrument's development. For differential equations, each instructor named "a colleague at their same institution" (p. 209).
- Kwon (a 2007 Word paper by the IO-DE co-author, read in full):
  - Rasmussen et al. 2006: "There was no significant difference between the two groups on routine problems. However, the IO-DE group did score significantly higher … on conceptual problems."
  - Kwon et al. 2005: a one-year follow-up "for a subset of the students" found "no significant difference in retention … on the procedural oriented items", and conceptual retention "positive compared to" traditional.
  - The IO-DE course also changed the content, to a dynamical-systems view.
  - It claims IO students outperformed "regardless of academic backgrounds and gender differences". Reinholz's differential-equations women (54.6 against 51.2, not significant) do not show a clear gain.
- Laursen & Rasmussen 2019 (proponents): "In general, such comparative studies show that IO students outperform non-IO students". IBL shows "no evidence of harm … despite reduced content 'coverage'" (p. 10).
- Evans & Dietrich (critics): "partially or minimally guided instruction is generally ineffective for novices, despite often being effective for experts" (p. 17). They report Johnson et al. 2020 with "522 students".
- URLs and labels:
  - https://par.nsf.gov/servlets/purl/10412957: read in part (introduction, methods, quantitative results).
  - https://www.math.auckland.ac.nz/mathwiki/images/c/c6/KWON.doc: read in full.
  - https://www.colorado.edu/eer/sites/default/files/attached-files/laursenrasmussencommentaryauthorversion0219.pdf: read in part.
  - arXiv 2206.12149: read in part.
- Evidence: observation (non-randomised sections, volunteer instructors); undergraduates. The 2005 and 2006 papers are known only from their co-author's account.
- Bears on: H7, H18, Q52, Q27.
- Goes against: a strong reading of H18 ("finding for oneself is better in general"). It supports a weak reading: conceptual outcomes, given a guide.
- The expertise remark points to recommending discovery where the learner already holds the surroundings (our inference).

**F7. Reinventing one definition takes weeks, and the learners' key shift mirrors a historical one.**
- Swinyard abstract:
  - "In separate teaching experiments, two pairs of students successfully reinvented a definition of limit".
  - The key was a shift "from an x-first perspective … to a y-first perspective".
  - The dissertation traces "two ten-week teaching experiments".
  - Contact hours and population are not stated in the abstract.
- Grabiner (read in full):
  - ε-δ proofs "took a hundred and fifty years to develop them. This means that it was probably very hard, and it is no wonder that a modern student finds the rigorous basis of the calculus difficult" (p. 185).
  - Cauchy's convergence definition "is the reverse of the error-estimating procedure that d'Alembert had used" (p. 190).
- Evidence: observation (two pairs of students; abstract only); a historian's testimony.
- Bears on: H7, H18, Q52.
- For Archē (our inference):
  - The input-first to tolerance-first reversal is a nameable move for a definition unit. Grabiner's case concerns series sums and Swinyard's concerns function limits, so the match is ours.
  - H18 should say whether "finding" covers definitions. If it does, the cost is of a different order.

**F8. In guided reinvention, a designer's thought experiment and a live guide carry the method.**
- Gravemeijer & Terwel:
  - "a route … along which a student is able, in principle, to find the intended mathematics by himself or herself has to be mapped out … the curriculum developer starts with a thought experiment … Knowledge of the history of mathematics can be used as a heuristic device" (p. 786).
  - Teachers or authors imagine "dealing with their probable reactions" (p. 786).
  - Freudenthal (1991), about the Socratic method: "Though the student's own activity is a fiction in the Socratic method, the student should be left with the feeling that it arose during the teaching process … with the teacher only acting as midwife" (p. 787). Freudenthal "did not subscribe to the Socratic method as such" (p. 787).
- Reinholz: reinvention "requires instructors to skillfully draw out and use student contributions"; "whole-class discussions are the primary mechanism" (p. 206).
- TAAFU (read in full): the course alternates "reinvention phases … and deductive phases (in which students prove important results based on formal definitions …)".
- Evidence: testimony and practitioner description.
- Bears on: H18, H19, P3.
- Goes against: the fixed aim, where a method aims at the *feeling* of having found it.
- For Archē (our inference): IO reinvents definitions and proves theorems deductively. That is a usable split for H18.

**F9. Freudenthal's "anti-didactical inversion" means teaching a finished result instead of the activity that made it. His successors apply it to teaching order.**
- Gravemeijer & Terwel: "Things were upside down if one started by teaching the result of an activity rather than by teaching the activity itself" (p. 780).
- Freudenthal (as quoted by Barbin): "people who teach mathematics as a ready-made system prefer anti-didactical inversion" (p. 21). Teaching "the number concept rather than number" is "an example of what I called the anti-didactical inversion" (p. 22).
- Barbin's cases are about order: "the phenomenological order goes from the notion of tangent to the notion of slope, while the anti-didactical order (which is the scholarly order) goes from the calculus of the slope to the tangent" (p. 28).
- Evidence: testimony. Freudenthal's own texts were not read.
- Bears on: H7, H16, P5, Q141. It supports H7's practice of making definitions.
- Possible conflict with P5 (our inference): P5 may have no unit kind that holds the activity that produced a definition.

**F10. Sources can make the unwritten rules of a proof discourse visible. Whether learners then acquire today's rules is undocumented.**
- Kjeldsen:
  - "By reading historical sources students can be acquainted with episodes of past mathematics where other meta-discursive rules governed the discourse" (§2).
  - Whether this develops "proper meta rules of our days mathematics is … much more difficult to document … more research needs to be done" (§7).
  - The university project work analysed by Kjeldsen & Blomhøj (cited as 2011) was "made in a rather unique educational setting" (p. 59).
- URL: ACF11009, read in part.
- Evidence: testimony and a design proposal. Population: university students (not read directly).
- Bears on: H7, Q02, Q141.

**F11. History supplies a definition's forcing problem and its rival forms.**
- Barbin:
  - Descartes "did not prove that these two definitions, one in terms of motions and the other in terms of equations, are equivalent".
  - "a notion takes is meaning in relation with problems … and a concept takes its meaning in relation with concepts into a theory" (p. 35).
- Grabiner: Cauchy "defined the derivative precisely to satisfy the relevant inequalities" (p. 191). "The ε corresponds to the initial letter in the word 'erreur'" (p. 193).
- Bressoud:
  - "It took several decades of wrestling … before mathematicians were willing to abandon the Riemann integral" (p. xii).
  - Harnack "kept making mistakes, but they were good mistakes", which "made explicit many of the misconceptions of his time" (p. xiii).
- Evidence: testimony (historians; a textbook author).
- Bears on: H7, Q02, Q63, Q141.
- For Archē (our inference): "define the concept so that existing proofs go through" is a nameable definition-making move. Historical failed definitions are sourced decoys.

**F12. A history-informed author chose small heads, and a motivated route over an elegant one.**
- Bressoud:
  - "I have intentionally avoided stating results in their greatest possible generality … Theorems that are true over any compact set are often stated only for closed, bounded intervals" (p. xii).
  - He rejects Riesz's route because "in defining the integral first and using it to define Lebesgue measure, the motivation for developing these concepts is lost" (p. xiii).
  - He deferred Heine–Borel and Bolzano–Weierstrass because, "historically, they are quite sophisticated insights" (p. xii).
- URL: https://assets.cambridge.org/97805218/84747/frontmatter/9780521884747_frontmatter.pdf. Read in part (preface).
- Evidence: testimony. Population: advanced undergraduates and beginning graduate students.
- Bears on: Q03 (supports the smallest form as head), H5, Q59 (a proof's motivation as a ranking criterion), H16.

**F13. Original sources are the most costly historical material, and enthusiasts' results may not transfer.**
- Oberwolfach report:
  - "the study of an original source is the most demanding and the most time consuming. It requires a detailed and deep understanding of the mathematics in question, of the time … and of the general context" (p. 1285).
  - Sources work by "making the familiar unfamiliar … can cause a reorientation of the learner's views" (p. 1286).
  - "There is no reason to believe that teaching which is done by an enthusiast with good results can easily and successfully be repeated by the average teacher" (p. 1288).
- Evidence: testimony.
- Bears on: H5, P3, P9, Q122.
- For Archē (our inference):
  - "Making the familiar unfamiliar" presupposes the familiar, which supports B.
  - Under P3, the reading guide must be written when the unit is made, by someone who knows the history.

**F14. University primary-source projects (C) replace the textbook treatment of a topic. Their published evaluation targets worldviews and challenges, not achievement against comparison groups.**
- TRIUMPHS home page: each project "is designed to replace a standard textbook treatment of that topic", with "instructor notes". Used in "over 240 classrooms at more than 100 different institutions".
- NSF outcomes reports (read in full):
  - "80 PSPs" at the close of the grant (2021).
  - The evaluation studies "students' worldviews …, as well as their learning of 'meta-discursive rules,'" and "students' challenges with a PSP learning experience".
  - No comparison of content achievement is mentioned.
- Pengelley: students "confront, comprehend, and practice mathematical induction … first from Pascal, not from their modern textbook" (Oberwolfach report, p. 1292).
- Watford et al. 2025 (abstract only): "limited examples of large-scale research … at the undergraduate level".
- Evidence: practitioner description. Population: undergraduates.
- Bears on: H5, H7.
- This is not outcome evidence. The Executive Summary is unread.

**F15. The evidence base for teaching with history was known to be thin.**
- Jankvist 2007: "Out of a total of 78 papers I was able to identify seven papers as being either clear-cut or somewhat empirical studies" (p. 84).
- The one college study among Siu's five is titled "effects of history of mathematics on attitudes … of college algebra students" (reference list).
- My search for a meta-analysis on achievement found none.
- Evidence: observation (a count of papers).

**F16 (new). A historical route reworked for teaching can itself become an anti-didactical inversion.**
- Barbin:
  - Avgerinos and Skoufi's historical calculus "consists in a re-construction where the result is a hybridization, not necessarily comprehensive by students and not more efficient than the classical calculus".
  - "we can imagine the danger of a terrible anti-didactical inversion, which would be the 'didactical transposition' of history of mathematics" (p. 37).
- URL: https://bibnum.publimath.fr/ACF/ACF15002.pdf. Read in part (introduction, pp. 27–29, 33–38).
- Evidence: expert testimony. The judgment on Avgerinos & Skoufi is Barbin's; no data were seen. Their population was not stated in what I read.
- Bears on: H7, Q141. It goes against design A1 as an entry route.

## 2. The person opposite the learner

**Who stands opposite the learner**
- **A1.** A lecturer or author who has done the historical reading. Glaubitz's table: source reading "has been done by teachers or by publishers and is not part of the teaching"; "lecture-style" (2011, p. 376).
- **A2.**
  - A designer who anticipates "probable reactions" (F8).
  - An instructor who elicits and connects ideas. Yannotta's four goals: generating student reasoning, building on contributions, shared understanding, connecting to standard notation.
  - Peers in whole-class discussion, which Reinholz calls "the primary mechanism". Who speaks there shaped the gender gap.
- **B.** A teacher and small groups, then writing tasks about the author (Glaubitz). Van Maanen notes that "the availability of an expert worked well" (p. 1316).
- **C.** An instructor, plus task sequences and instructor notes.

**Stand-ins without a teacher (our inference; none tested)**
- A written learning route with anticipated reactions and replies (the RME thought experiment, written down).
- A PSP-style task sequence.
- Toeplitz's indirect diagnosis built into the unit.

**What the evidence suggests for a solo learner**
- In F1, sources without an anchor failed even with a teacher in the room.
- IO's mechanism is live discussion, which a solo learner lacks.
- Evans & Dietrich's "effective for experts" suggests a profile-gated recommendation (our inference).

## 3. Per design: claims, outcome evidence, costs, and what it implies for H5, H7 and H18

**A1: genesis used to introduce**
- Claims (testimony): a "natural and truly scientific method of instruction" (Klein, p. 268). Toeplitz's dust of time drops away.
- University outcome study: none found. School level: F1, which is closer to C, was negative.
- Costs: distortion (F5); the route can turn into a new inversion (F16); "does not seem very feasible" (Glaubitz 2011, p. 376); it needs a historically read teacher.
- H5, H7, H18 (our inference): H7 yes, as material shown after the definition is held. Do not open a unit with it.

**A1-ind: history used only by the designer**
- Claims: diagnosis and order (F3).
- University outcome study: none. There are reported parallels for variance and algebra (F3, from another source's account).
- Costs: designer time; the history still needs sources.
- H5, H7, H18 (our inference): it informs H18 recommendations and the route order of H16.

**A2: guided reinvention / IO**
- Claims: ownership; formal mathematics emerges "as a consequence of (not a starting point for)" student reasoning (Yannotta).
- University outcome study: yes, non-randomised. Results: conceptual gains, procedural parity, one positive retention follow-up, algebra not significant overall, gender gaps (F6).
- Costs:
  - Weeks per definition (F7).
  - Skilled facilitation (F8).
  - "reduced content 'coverage'" (Laursen & Rasmussen).
  - "Reinvention, in this view, is a waste of time" (critics cited by Gravemeijer & Terwel, p. 792).
- H5, H7, H18 (our inference): reinventing definitions is what A2 practises (H7). H18 is supported only weakly, with a guide.

**B: hermeneutic reading after learning**
- Claims: strangeness with an anchor deepens understanding; reorientation (F2, F13).
- University outcome study: none found. School level: one positive non-randomised study (F2), and one negative Dutch study known only from another source's account.
- Costs: the most demanding activity; an expert guide; unclear appeal to the most interested learners (F2).
- H5, H7, H18 (our inference): H5 yes, as an attachment after a modern proof.

**C: sources as the first reading**
- Claims: students "act like mathematicians themselves" (TRIUMPHS).
- University outcome study: no achievement comparison found. The evaluation targets worldviews and challenges (F14).
- Costs: reading load.
- H5, H7, H18: no basis yet.

**Searches for the outcome question**
- The sweep's six searches are listed in its notes.
- Mine, verbatim:
  1. "TRIUMPHS Final Evaluation Report Executive Summary primary source projects"
  2. "primary source projects undergraduate mathematics students' learning outcomes study TRIUMPHS Can Clark pdf"
  3. "Kwon Rasmussen Allen 2005 'retention of mathematical knowledge and skills' differential equations School Science and Mathematics pdf"
  4. "Rasmussen Kwon 2007 'An inquiry-oriented approach to undergraduate mathematics' Journal of Mathematical Behavior retention conceptual pdf"
  5. "meta-analysis effect of history of mathematics integration on students' mathematics achievement"
  6. "van Gulik-Gulikers 2005 'Meetkunde opnieuw uitgevonden' proefschrift Groningen pdf summary"
  7. "Fried 2001 'Can mathematics education and history of mathematics coexist?' pdf 'radical accommodation'"
- I also queried api.nsf.gov for awards 1523494, 1524065 and 1523747.

**Strongest evidence against each candidate, and against the hypotheses**
- **Against F2 / B:** van Gulik-Gulikers (discomfort; hypothesis not confirmed); the plenary's liking drop among keen pupils; the 7-to-3 allocation; the experimental group's better prior mark; author allegiance.
- **Against F1's reading:** the genetic arm's lost practice time and the single topic.
- **Against F6 / H18:** algebra not significant; women's scores; volunteer instructors; content confound; critics' cognitive-load argument.
- **Against F3 / A1-ind:** Fried & Jahnke's "symmetric relation" (F3) and Pringsheim's "case to case" (F4).
- **Against H5's original proofs:** cost and enthusiast dependence (F13); Fried's distortion argument (F5).

## 4. Case-study questions (our inference unless a finding is cited)

- **Q02.** History shows rival definitions coexisting unproved-equivalent. Barbin's notion/concept split is one way to file them (F11).
- **Q03.** Smallest form as head (F12).
- **Q27.** IO practises the making of definitions only with live discussion (F6, F8). No judge-free form was found.
- **Q52.** Recommend finding where the learner holds the anchor (F1, F2, F6). Definitions cost weeks (F7). History can flag stalls (F3).
- **Q58, Q141.** Toeplitz's "genesis of problems, facts, and proofs" suggests a separate "how it was found" text. The evidence places it after "why it is true".
- **Q59.** For a reader with no profile, modern first and historical after (F1, F2; school level only). Bressoud ranks a motivated route above an elegant one (F12).
- **Q122.** An original proof enters for reorientation (F13). A modern rewrite of it is a different object (F5).
- **Q132.** Historical claims need cited historians (F5, F3). Bressoud credits a reader who corrected "many of my historical and mathematical errors" (p. xiii).

## 5. Sources

| Key | Citation | URL | Label | Local file | Relied on |
|---|---|---|---|---|---|
| GlaubitzPL | Glaubitz, M. R. The use of original sources in the classroom: empirical research findings (plenary text, undated) | https://bibnum.publimath.fr/ACF/ACF11033.pdf | read in full | acf11033.txt | yes |
| Glaubitz2011 | Glaubitz, M. R. (2011). ESU 6, 373–381 | https://bibnum.publimath.fr/ACF/ACF08036.pdf | read in full | glaubitz2011.txt | yes |
| FriedJahnke2015 | Fried & Jahnke. A look at Otto Toeplitz's (1927) paper. ESU 7, 183–194 | https://bibnum.publimath.fr/ACF/ACF15016.pdf | read in full | acf15016.txt | yes |
| Barbin2015 | Barbin, É. Philosophies and theories behind history and education. ESU 7 plenary, 21–38 | https://bibnum.publimath.fr/ACF/ACF15002.pdf | read in part (pp. 21–22, 27–29, 33–38) | acf15002.txt | yes |
| Reinholz2022 | Reinholz et al. (2022). JRME 53(3), 204–226 | https://par.nsf.gov/servlets/purl/10412957 | read in part | reinholz2022.txt | yes |
| Kwon2007 | Kwon, O. N. An inquiry-oriented approach to undergraduate mathematics (Word file, 2007) | https://www.math.auckland.ac.nz/mathwiki/images/c/c6/KWON.doc | read in full | kwon.txt | yes |
| LaursenRasmussen2019 | Laursen & Rasmussen (2019). I on the prize. IJRUME (author manuscript) | https://www.colorado.edu/eer/sites/default/files/attached-files/laursenrasmussencommentaryauthorversion0219.pdf | read in part (pp. 6–10) | lr2019.txt | yes |
| EvansDietrich2022 | Evans & Dietrich. arXiv 2206.12149 | https://arxiv.org/pdf/2206.12149 | read in part | arxiv2206.12149.txt | yes |
| Grabiner1983 | Grabiner (1983). AMM 90(3), 185–194 | https://isidore.co/misc/Physics%20papers%20and%20books/Zotero/storage/U47JJ4IL/Grabiner%20-%201983%20-%20Who%20Gave%20You%20the%20Epsilon%20Cauchy%20and%20the%20Origins%20o.pdf | read in full (spacing defects) | grabiner1983b.txt | yes |
| GravTerwel2000 | Gravemeijer & Terwel (2000). J. Curriculum Studies 32(6) | https://www.fisme.science.uu.nl/publicaties/literatuur/2000_gravemeijer_terwel_over_freudenthal.pdf | read in part (pp. 780–781, 786–787, 791–792) | grav_terwel2000.txt | yes |
| Kjeldsen2011 | Kjeldsen, T. H. ESU 6, 51–60 | https://bibnum.publimath.fr/ACF/ACF11009.pdf | read in part (§§1–2, 5–7) | acf11009.txt | yes |
| Klein1932 | Klein, Elementary Mathematics from an Advanced Standpoint, tr. 1932 | https://archive.org/download/elementarymathem032765mbp/elementarymathem032765mbp_djvu.txt | read in part (pp. 6–7, 268) | klein1932.txt | yes |
| Bressoud2008 | Bressoud, A Radical Approach to Lebesgue's Theory of Integration, front matter | https://assets.cambridge.org/97805218/84747/frontmatter/9780521884747_frontmatter.pdf | read in part (preface) | bressoud_lebesgue_front.txt | yes |
| OWR2006 | Furinghetti, Jahnke & van Maanen (eds.), Oberwolfach Report 22/2006 | https://ems.press/content/serial-article-files/46052 | read in part (introduction; Pengelley, Clark, Dematté, Jahnke, van Maanen) | owr2006.txt | yes |
| Jankvist2007 | Jankvist (2007). NOMAD 12(3), 83–105 | https://ncm.gu.se/wp-content/uploads/2020/06/12_3_083106_jankvist.pdf | read in part (pp. 83–97, notes) | jankvist2007.txt | yes |
| NSFoutcomes | NSF project outcomes reports, awards 1524065 and 1523747 (2021) | https://api.nsf.gov/services/v1/awards/1524065.json | read in full | nsf_outcomes_1524065.txt, nsf_outcomes_1523747.txt | yes |
| TRIUMPHSweb | TRIUMPHS home page | https://triumphs.ursinus.edu/ | read in full | triumphs_home.txt | yes |
| TAAFU | Larsen, TAAFU project page | https://web.pdx.edu/~slarsen/TAAFU/index.html | read in full | taafu.txt | yes |
| Yannotta2022 | Yannotta, workshop slides, 2022 | https://www.fi.uu.nl/en/summerschool/docs2022/2022-08-18-Yannotta-Higher%20Education%20Trajectories%20(Part%201%20&%202).pdf | read in part | yannotta2022.txt | minor |
| Nooney2002 | Nooney (2002). Review of Fried 2001. The Mathematics Educator 12(1) | https://openjournals.libs.uga.edu/tme/article/download/1839/1747 | read in part (pp. 1–2) | tme1839_flow.txt | yes |
| Swinyard2008 | Swinyard, PhD thesis, Portland State | https://pdxscholar.library.pdx.edu/open_access_etds/6125 | abstract only | pdx6125.txt | yes |
| Watford2025 | Watford, Clark & Can (2025). TME 22(1), 149–181 | https://scholarworks.umt.edu/tme/vol22/iss1/9 | abstract only | tme_2025.txt | minor |
| BernardesRoque2015 | Bernardes & Roque. ESU 7, 153–164 (a pilot with six school teachers) | https://bibnum.publimath.fr/ACF/ACF15014.pdf | read in part (abstract, pilot study) | acf15014.txt | no |
| FriedBernard2005, ClarkBarnett2024, FriedJahnkeSiC, Wang2017 | as in the sweep | as in the sweep | as in the sweep | as in the sweep | no |

**Known only from another source's account:** Toeplitz 1927; Freudenthal 1973, 1983/1999, 1984 and 1991; Pringsheim 1897; Johnson et al. 2020; Kwon et al. 2005; Rasmussen et al. 2006; van Gulik-Gulikers 2005; Tzanakis & Kourkoulos 2007; Harper 1987; Sfard 1995; Avgerinos & Skoufi 2010; Jahnke 2000; Fried 2001 (abstract only).

## 6. Leads that failed, and refusals

**Leads that were wrong or need correcting**
- Kwon, Rasmussen & Allen 2005: the pages are given as 227–239, 227–240 and "1–13" in different sources. One search result gives the author order Kwon, Allen, Rasmussen.
- Pringsheim's year: 1897 (Fried & Jahnke) against 1898 (Glaubitz).
- Toeplitz English edition: 1963 (Fried & Jahnke) against "1983" (Glaubitz). The 2007 reprint with a Bressoud foreword is not verified.
- Toeplitz 1927 page range: 88–100 or 90–100.
- Jahnke 2000's three labels: the reorientation idea is confirmed only through Oberwolfach (p. 1286). "Replacement" appears there only as "replaces the usual". "Cultural understanding" is unconfirmed.
- Kjeldsen & Blomhøj appears as "2011" in Kjeldsen's text and as 2012 in the lead.
- The sweep's "two ten-week experiments" for one definition was corrected (F7).

**Fetches that failed**
- TRIUMPHS Executive Summary: two curl attempts got "Connection reset by peer"; the Wayback copy failed with "ws_closed_mid_exchange"; WebFetch returned HTTP 503. These are network failures, not policy denials. **Flag for the owner to fetch. Most important.**
- eurekalert.org (press release on van Gulik-Gulikers): 403. **Flag: the van Gulik-Gulikers 2005 thesis, the strongest known evidence against B.**

**Not obtained:** Larsen 2013, Johnson et al. 2020, Kwon et al. 2005, Rasmussen et al. 2006, Swinyard 2011, Fried 2001, Jahnke 2000, Freudenthal 1973, Clark et al. 2022 (ZDM).

**Searches that found nothing:** No meta-analysis on achievement was found.


---

## Working notes S4 (verbatim, to be removed)

# S4 final (deep reader): problem sheets with defence, and the Moore method (field C)

**Conventions.** Translations from Russian are mine; Russian originals are beside each quote that carries a verdict. Page numbers are printed pages. For Davidovich2008 and GK2010 I mapped them by per-page extraction and checked them against rendered page images. No WebFetch was used. Every "read" label is for text I extracted and read myself.

**Populations.** Russian material: highly selected pupils aged about 13–17. School 57 screens "several thousand candidates" to find 15–20 (Davidovich2008 p. 10). IBL: US undergraduates. Moore and Gelfand: graduate students and mathematicians. **No source studies adults learning alone.**

## 0. What I changed from the sweep, and why

1. **F11.** Neretin's "'basically solved' is almost solved" and Konstantinov's plus-minus describe **olympiad marking**, not acceptance of sheet problems. I relabelled them.
2. **F8.**
   - The figures 55.1/47.7 and 50.4/42.9 are Reinholz 2022's own Table 3 (20 classes), not Johnson 2020. For all students, algebra was not significant (44.4 vs 41.4).
   - The proof test had 63 paid volunteers among 77, all from number theory at one campus. IBL students accepted one invalid argument more often (41% vs 26%).
   - Laursen2014 itself says IBL changed women's "perceptions of their competence", not their achievement.
   - I added Evans and Dietrich 2022 as counter-evidence. Laursen2014 and KoganLaursen2014 are relabelled "read in part".
3. **F7.** The theorem-formulating, false-proposition and "change a theorem" techniques are **Jones's**, not Moore's. Moore also called on the weakest students first, stopped heckling, and describes "a serious community effort". The Russian sources play competition down, so "against P1" becomes "split".
4. **F4.** The pupils who stumbled were "a noticeable number", not "many".
5. **F5.**
   - The correspondence school (VZMSh) ran on a book, selected problems, and written correction with resubmission, not bare sheets.
   - The pass-rate claim covers only the written examination "in the first years".
   - New from Shen 2023: proof problems "fit badly" when checkers are inexperienced.
6. **F1 and P2: counter-evidence added.**
   - KKB §6: dialogue suits early stages, sheets suit maturing pupils.
   - GK2010: content is "only a means, a pretext".
   - Konstantinov: "complete, not sampled" checking.
7. **Labels and dates.**
   - "Konstantinov2010" is a page dated 26.03.2001, which KS2021 cites as 2010 congress theses.
   - The Alekseev PDF is likely an unauthorised scan ("TeAM YYePG" signature).
   - KKB is now read in full.
   - Kogan–Laursen's "within two years" applies to the course counts.
   - I dropped "about 280 pages" for Alekseev.
8. **New sources read:** Shen 2023; Gelfand and Shen, *Algebra*, preface; Davidovich2008 "О содержании курса".

## 1. Candidate findings

**F1. The practitioners place the substance in the one-to-one exchange, not in the sheet. They also say written sheets suit maturing, independent learners.**

Quotes:
- Davidovich2008 p. 12: "the content of the sheets is only the outer frame of the teaching process. Its essence is the closest professional contact between a teacher who can teach and a pupil who wants to learn" («содержание листков является лишь внешней канвой учебного процесса. Суть его — в теснейшем профессиональном общении учителя…»).
- p. 11: if the talk "becomes a test or examination … only the appearance of the teaching process remains" («остается лишь одна видимость»).
- pp. 7–8: the talk adds other solutions, returns to old sheets, and new definitions and problems. Its aim is "filling the 'voids' between problems, creating a whole picture" («заполнение „пустот“ между задачами»).
- GK2010 p. 8: questions differing by pupil "fill the gaps between the problems and definitions of the sheet, creating (at least ideally) an individual course for each pupil" («индивидуальный курс для каждого школьника»).
- GK2010 p. 12: "informal ideas and analogies" cannot be put as problems; "the teacher must keep them in mind".
- Konstantinov2001: "The main role of the teacher is not to tell and explain but to check carefully, to get to the bottom of any errors" («не в том, чтобы рассказывать и объяснять, а в том, чтобы тщательно проверять»).
- KKB §5.3: for forming concepts, "the sheet can complement but not replace dialogue" («Листок может дополнять, но не заменять диалог»).
- KKB §5: comments "can of course be put into a sheet", but explaining "why the constructions and concepts are exactly these" needs dialogue.
- KS2021 p. 426: the teacher "can even be the text of a book, though of course it is best" when understanding comes "from the communication of living people" («Им может быть даже и текст книжки»).

**Strongest counter in hand:**
- KKB §6: "this does not mean dialogue is better than sheets … dialogue is better at the early stages … and as pupils develop it is fitting to use thematic sheets more often for practice in independent work" («по мере развития учеников уместно чаще использовать тематические листки для упражнения в самостоятельной работе»).
- GK2010 pp. 10–11: the material is "for us only a means, a pretext for mathematical communication" («лишь средство, повод»). That aim is not Archē's.

*Evidence:* expert testimony from practitioners about their own system. *Population:* other (selected Moscow pupils aged about 13–17; KKB also covers younger circle members).

*Bears on H20, H22, P3, Q116, Q148:*
- **Against** the idea that a library plus an accept/reject checker is all of teaching.
- The core move is a follow-up question that depends on the answer, which goes **against** P3 for concept formation.
- KKB §6 weakens this for mature learners.

*For Archē (our inference):*
- Back-links, other approaches and counterexamples can be authored ahead (H3, H5).
- Diagnosis, the next question, and "why this definition" are what the sources keep for a live person.

*Limits:* self-description by teachers of children; nothing measures what the talk added.

**F2. The sheets are credited with structure: the order is the hint, and the author sets the step size.**

- Konstantinov2001: beginners cannot tell "for every C there is x greater than C" from "there is x greater than every C". So "the teacher's main way of hinting becomes the structuring of the material" («основным способом подсказки учителя становится структурирование материала»).
- GK2010 p. 7: pupils climb "as up the steps of a staircase", with steps "high enough to be interesting but low enough that each is within reach". The authors admit the claim of discovery holds "some slyness" («некоторое лукавство»).
- GK2010 p. 8: a sheet is "the plan of a mathematical article in definition–theorem–proof style, in which pupils fill in the omitted proofs".
- GK2010 p. 12 note: teachers who hurry past the easy opening problems: "Nothing good usually comes of it".
- KKB §3 lists seven advantages, among them:
  - mastery "largely reduces to a sequence of solved problems";
  - "A proof the pupil invented himself is worth a great deal" («Доказательство, придуманное самим учеником, дорогого стоит»).
- KKB §2.1, quoting Rubanov: "print problems and theoretical comments one at a time, arranging an individual trajectory for each pupil". This is a pre-digital computed lesson.
- KKB §6, quoting Rozov: the staircase method's "most outstanding example" is a book, Yaglom and Boltyanskii's *Convex Figures*.
- Constraints as method, Davidovich2008:
  - "All problems are to be solved using the principle of induction stated at the start of the sheet" (pp. 92–93).
  - Name the field axiom used at each step (pp. 92–93).
  - Solve one limit problem by a set scheme: "not always simpler, but the aim is practising the technique" («цель — отработка приема», pp. 96–97).
- Jones1977: theorems that were too hard were "broken down into easier lemmas". Extra lemmas are added "for a weak group" and omitted "for a strong group".

*Evidence:* expert testimony. *Population:* selected pupils; graduate and undergraduate students.

*Bears on H4, H18, P5, Q18, Q52:*
- The working unit is a sequenced run of problems with definitions between them. That is nearer a computed lesson (P5) than H4's single unit.
- Q18: a technique is practised by imposing it as a constraint.
- Q52: "find it yourself" depends on author-set step size, adjusted to the learner.

**F3. Every practitioner account lists costs.**

KKB §3 lists eight drawbacks. Among them:
- pupils "do not see different solutions, do not learn to present, to listen to each other, to argue";
- "the sheet method is poorly suited to strategic discussion" («к стратегическому обсуждению листковый метод приспособлен плохо»);
- weak pupils may solve nothing;
- it does not teach learning from others.

Further in KKB:
- Rubanov (§2.1): "a thematic sheet is in itself a strong hint" («сильная подсказка»), and it removes intrigue.
- Sheets are "effective for strong pupils who can work alone". A teacher of average children (note 7) finds an unchanged sheet "ineffective".
- Ratings "arise naturally" and "can demotivate the weak half".
- §6: pluses only "with moderation, so that pluses, as an external stimulus, do not crowd out … internal stimuli".

Davidovich2008 pp. 11–13:
- In the first months, demands are felt as "hostility".
- With no set homework there is "eternal debt to the teacher … the stream of these problems is endless" («ощущение вечного долга… поток этих задач нескончаем»).
- Monotony; no training in reading or in group work.
- For teachers, "hard and practically unpaid labour".

GK2010:
- p. 7 note: choosing problems and definitions is not taught, "and even the need for it is hidden" («скрыта»).
- pp. 12–13: a "short breath": the staircase "does not regularly reach really hard things".

Illusion of discovery:
- Neretin2021 p. 5: a pupil could feel he had "all but invented the theory of limits", but "this was illusory: in reality he was led in small steps along carefully laid and groomed paths" («это было иллюзорным – в действительности его вели малыми шагами по тщательно проложенным и ухоженным тропинкам»).
- Jones1977: plant notions so the student "will have the feeling that he discovered it himself". After months of proving, "it becomes quite difficult to get students to read mathematics".

Deadlines: KS2021 p. 427 says unhurriedness "is not absolute: … there are 'deadlines'" and debts are "restructured".

*Evidence:* expert testimony; Neretin is a memoir. *Population:* selected pupils; graduate and undergraduate students.

*Bears on:*
- **H18 and the fixed aim:** discovery inside a designed ladder can be guided reconstruction that feels like discovery.
- **H13:** the endless stream produced "eternal debt", and deadlines were added. This is partly **against** H13 as an unmixed good.
- **H7, H19:** problem choice is hidden by the format.
- **P1:** pluses were kept, with warnings.

*Limits:* the costs are stated, not measured.

**F4. School 57 gates the core route and keeps the class in step, which goes against H14. It adds an examiner other than the pupil's own teacher, and Konstantinov demands complete checking.**

- Davidovich2008 p. 8: required problems are handed in in order. Next-sheet problems "can be accepted only when the previous required sheet is closed" («лишь тогда, когда предыдущий обязательный листок закрыт»). No one should lag or run ahead. Optional sheets may be taken "at any moment" after first issue.
- GK2010 p. 11: "a more or less linear route" with "radial excursions".
- The record: pluses in a journal, no marks (p. 7). Tests come "when, in the teacher's view, they are ready" (p. 9).
- GK2010 pp. 8–10: about twice a year an examination "which pupils never take with their own teacher", with mathematicians invited.
  - Problem-solving "is generally clear anyway (though an independent check is useful, especially for finding isolated gaps in the most unexpected places)" («особенно для обнаружения отдельных лакун в самых неожиданных местах»).
  - It also judges what the familiar teacher misjudges: how clearly the pupil expresses thoughts.
- Konstantinov2001: "not sampled control at a test or examination, but complete control" («не выборочный контроль … а сплошной контроль»).
- Davidovich2008 pp. 96–97: a problem "unexpectedly caused difficulty for a noticeable number of pupils who had finished the sheet" («у заметного числа школьников, закончивших листок»): (x_n) converges, (y_n) diverges; can (x_n + y_n) converge?

*Evidence:* expert testimony. *Population:* selected pupils.

*Bears on:*
- **H14: against** for the core route. The gate also kept a class together, a reason that does not apply to one adult.
- **H15:** the gate was "every required problem defended", stronger than one proof within reach.
- **H17:** the record held only pluses on problems.
- **P2: mixed.** Ordinary work was all checked, but an outside examiner was added.
- **Q108:** option (b).
- **Q80:** finishing a sheet did not secure a neighbouring question.

**F5. The correspondence school ran on a book, selected problems, and written correction with resubmission. Its founders name what it lost.**

How it worked:
- Glagoleva2004 (extract): booklets by Gelfand and others replaced lectures. Mekhmat students worked with pupils, "checking their work, analysing errors and giving instructions for correcting them" («разбирая ошибки и давая указания по их исправлению»).
- Pupils did 7–8 assignments a year of 20–30 problems, solvable "having studied the corresponding text … and worked through the examples", written "WITH FULL JUSTIFICATION". It was to be "a school where they learn, not compete".
- Shen2023, a checker from 1974: pupils got the books "and a list of selected problems". Notebooks "with remarks were sent back; if there were many errors, they were offered to correct the solutions and send them for re-checking" («предлагалось исправить решения и прислать исправленное для повторной проверки»).
- Shen2023 on entrance problems: they must be easy to check, because checkers are students "without much experience of reading pupils' work". They should minimise the case where a pupil "thinks he solved it correctly but it was not accepted (in particular, problems 'to prove' fit badly)" («задачи „на доказательство“ подходят плохо»).

What was lost:
- Glagoleva2004: "the correspondence school, alas, cannot teach the oral answer" («не может научить устному ответу»).
- Konstantinov2001: "not enough personal contact between teacher and pupil" («не хватает личного контакта»).

What was claimed:
- "In the first years", about 30% of its graduates failed the written mekhmat examination, against 70% of all applicants. They had no advantage on the oral. Once admitted, they "gradually caught up with (and sometimes overtook)" Moscow pupils. There was no selection control.
- KKB §3: sheets "with a preface allow one to understand a question at a good level".
- KKB §4: one author's best experience was letters with pupils about generalisations and other approaches.

*Evidence:* testimony; one uncontrolled observation. *Population:* other (self-selected pupils across the USSR).

*Bears on P3, H20, H22, Q116, Q148:*
- The closest analogue to Archē kept a human reader who wrote back and asked for resubmission.
- Judging proofs was hard for weak checkers.

*For Archē (our inference):* the VZMSh analogue is to return comments on the learner's own text and require a corrected resubmission (Q148 option (a)). That needs a competent reader, which goes **against** a strict P3.

*Limits:* the Glagoleva text is an extract on a third-party site. Gelfand's book prefaces were not read (section 5).

**F6. Coverage is low in every source, and the Russian authors say coverage is not the aim. That aim differs from Archē's.**

- Neretin2021 pp. 4–5: three years went on what mekhmat covered in about a month, "and in the end almost nothing was covered in 2–3 years" («почти ничего не проходилось»).
- KS2021 p. 428: in two years, "something close to the first semester of analysis". Content matters less than "the ability for creative mathematical activity".
- Konstantinov2001: "No harm if little has been covered" («Не беда, если пройдено мало»).
- Davidovich2008:
  - p. 6: 32 required and 22 optional sheets in four years at 4 hours a week.
  - Contents: the required route runs from set theory and the real-number axioms to Taylor's formula and the definite integral.
  - Optional sheets: eight on linear algebra, plus metric spaces, the Lebesgue criterion, compactness and multivariable analysis.
  - pp. 14–15: the course looks towards "multivariable analysis ending with Stokes's theorem".
- GK2010 p. 9: enough volume "with the sheet system alone is hardly realistic" («малореально»), so later years add books and lectures.
- Jones1977: a complex-variables sequence took two years to write, "to yield the Cauchy Integral Theorem in one quarter". Reading is added with an examination "mostly (70%) on Kelley".
- KoganLaursen2014 p. 197: "'covering' less material in inquiry-based sections had no negative effect on students' later performance in the major". The measure is later grades.

*Evidence:* testimony; one records study. *Population:* selected pupils; graduate students; undergraduates.

*Bears on H13, H16, H18, P7, P9, H5:*
- Wide use of H18 costs many hours per theorem and costly authoring.
- Every tradition adds reading as learners mature, which supports H5.
- **Against transfer:** these traditions trade coverage for habits of mind. Archē's aim is an extensive part of mathematics.

**F7. Moore: the class checks and the instructor withholds help, with competition as a driver. The Russian traditions play competition down.**

From Jones1977:
- Moore chose a class "as homogeneously ignorant (topologically) as possible"; "competition was one of the driving forces".
- Students "would make sure that the proof presented was correct and convincing". Moore "sternly prevented heckling", in "a serious community effort to understand the argument". He called on the less successful students first.
- An unpatched flaw meant sitting down. Leftover theorems were "nearly all … proved in some subsequent year".
- "The instructor must not help." Show an elegant proof "possibly 'never'": "his elegant argument drove my ugly one out of my mind". Wording is discussed "on the student's own argument".
- Students' improvements were named after them in Moore's book.
- Albert Report, as quoted: 25% of 1915–54 Texas PhDs were in the national top 15% for productivity, against 5–20% for the other schools named. No control.
- Jones's own variants: ask for theorems from definitions; state false propositions; "change a theorem until they can prove it".

Against competition:
- Davidovich2008 p. 13: "competitiveness takes far from first place" («соревновательность … далеко не первое место»).
- Konstantinov2001: a speed contest is "alien to the spirit of science".

*Evidence:* testimony. *Population:* graduate and undergraduate students; selected pupils.

*Bears on:*
- **P1:** split.
- **Q148:** showing the library's proof can displace the learner's own (supports option (a)).
- **Q123:** learners' improvements entered the canonical text under their names.
- **H7:** Jones's variants.
- **Q52:** "sit down, try later".

**F8. Comparison studies of the descendants exist. None is randomised. The headline measures are self-report and later grades, and the one test of understanding found no overall difference.**

Laursen 2014:
- "Quasi-experimental … assignment … was outside our control". More than 100 sections at four campuses; "general measures … rather than course-specific content assessments".
- Self-reported gains (SALG-M, N = 902): IBL main effect 0.24 SD on cognitive gains, from unadjusted means. Non-IBL men were 0.46 SD above non-IBL women; in IBL, women and men were "nearly equal".
- The authors: IBL "does not appear to alter women's intellectual achievement … but rather their own perceptions of their competence" (p. 10).

Laursen 2011 (pp. v–vi, 17–18, 91–95):
- Oral examinations "by an expert panel of mathematicians" were dropped for "modest interest … and the high logistical complexity". Common exam items failed over fears of "teaching to the test".
- Proof test: 42 IBL and 35 non-IBL number-theory students, post only, mostly paid volunteers. "No general differences in their scores overall or on specific problems", with "some evidence" of better recognition. IBL students called invalid Argument 9 "fully rigorous" more often (41% vs 26%).

KoganLaursen2014:
- 3,212 students; the honours section was matched, 197 of 962.
- Overall effect "modest". L1 low achievers reached effect sizes up to 0.90, but "only two of the group differences were statistically significant".
- "Grades and course-taking choices are blunt instruments."

Reinholz2022:
- 20 inquiry-oriented classes, end-of-term content assessment, against non-inquiry samples.
- Men gained (DE 55.1 vs 47.7; algebra 50.4 vs 42.9). Women did not differ; inquiry-algebra women scored 35.7 vs 39.6 (not significant).
- Men outscored women in 15 of 20 inquiry classes.

EvansDietrich2022 (critical review):
- Laursen relied on self-report, enthusiastic instructors and no random assignment.
- They cite the "expertise reversal effect": problem-solving gains advantage as expertise grows.

*Evidence:* observation (non-randomised section comparisons); one critical review. *Population:* undergraduates.

*Bears on H18, Q108 and the fixed aim:*
- The headline is "the feeling of it", which the fixed aim excludes, and its authors call the gender effect perception.
- Expertise reversal suggests H18 fits learners with a base, as H12 assumes (our inference).

*Limits:* this is collaborative IBL, not Moore's form, and not adults alone.

**F9. In the Gelfand seminar, the leader performed non-understanding and listeners were made to explain.**

- Gerovitch2016 p. 62: "the incredible skill of non-understanding". "Gelfand's 'lack of understanding' precisely clarified the subject"; he taught "to separate the essential from the non-essential".
- p. 63: a "trial listener" who says they understand is invited "to the blackboard to explain". Participants valued "the habit of focusing on the simplest example that captures a phenomenon".
- p. 65: "conceptual understanding, rather than technical dexterity".
- Costs: "ruthless ridicule" (p. 52) and "dependency" (p. 65).
- Shen2023 corroborates "control listeners" sent to retell, and requests for "simple examples instead of general definitions".

*Evidence:* a historian's synthesis of memoirs; a memoir. *Population:* mathematicians and students.

*Bears on H22, Q108, H1.* *For Archē (our inference):* "explain this step" is the written stand-in, and someone must read the answer.

**F10. Problem-form books replace the defence with hints, solutions and self-comparison.**

- Pólya–Szegő: "no mere collection of problems … the systematic arrangement"; "imparting of factual knowledge is … secondary".
- Alekseev2004, Arnold's preface: in 1963–64, "the students were led to Riemannian surfaces in a sequence of elementary problems". Alekseev's preface: when a problem is "too difficult", the "Hints, Solutions, and Answers" chapter "will help".
- Gelfand and Shen, *Algebra* preface: "solve the problem; compare your solution with the one given in the book (if there is one); go on to the next problem… If there is no solution, you may boldly read on and return to this problem another time" («сравнить своё решение с приведённым в книге»).

*Evidence:* expert testimony. *Population:* other (selected pupils; advanced students).

*Bears on H18, H20, P3, Q148, Q52:*
- Self-comparison is the no-reader stand-in. It does not check the reader's argument.
- "Read on and return" is a stopping rule.

**F11. "Solved" was judged by a reader at a level set per pupil, and some debts were made to fall due.**

- Davidovich2008 p. 9: "the level of discussion of each problem … depends on the pupil's abilities and is regulated by his teacher" («Уровень обсуждения … регулируется его преподавателем»).
- Strictness per stage: name the axiom at each step (pp. 92–93). The course is "formally closed", so school facts may not be used unproved (GK2010 p. 13).
- Debts fall due:
  - an optional problem "will have to be solved sooner or later" («рано или поздно придется», pp. 94–95);
  - the sine of a sum must be solved before differentiating the sine (pp. 98–99);
  - Moore's leftovers were proved in later years.
- Habituation: for statements about the empty set, "habituation is needed rather than understanding" («привыкание, чем понимание», pp. 90–91).
- Olympiads only: marking is "solved or not solved", and a plus-minus counts as solved (Konstantinov2001); "'basically solved' is almost solved" (Neretin2021 p. 5).
- Q82, weak: preparing for the examination is a chance to "recall what was covered" (GK2010 p. 9).

*Evidence:* testimony. *Population:* selected pupils.

*Bears on Q116* (option (d), enforced by a person), *Q39, Q82, H15.*

## 2. The person opposite the learner

**What they do:**
1. Accept or reject.
2. Ask answer-dependent follow-ups: "a stream of unexpected questions", and "side questions" when the pupil is stuck (Neretin p. 5).
3. Name the error.
4. Supply other solutions, back-links and analogies.
5. Set the demand "slightly beyond" the pupil: "the method of developing discomfort" («метод развивающего дискомфорта», Davidovich p. 11).
6. Regulate load, morale and deadlines.
7. Decide readiness for a test.
8. Set the rigour per pupil.
9. Stay for years, with 3–5 pupils per teacher (GK2010 p. 8).
10. In Moore's class, peers check. In Gelfand's seminar, the leader feigns non-understanding.
11. An outside examiner checks twice a year.

**What stood in for them:**
- Written remarks and resubmission by post (VZMSh). Its founders say it could not teach the oral answer.
- Books: hints, solutions, and "compare your solution with the book's".
- KS2021: "even the text of a book".
- KKB §6: sheets for maturing pupils.

No source measured what any stand-in loses.

## 3. University-level comparison or outcome studies

- **Sheets, correspondence school, Gelfand seminar:** no. Testimony, memoirs and one uncontrolled pass rate only. Searches: sweep's five; mine on the Gelfand prefaces (2), the Glagoleva article, and Konstantinov 1966.
- **Strict Moore method:** no; only the Albert figure. Smith (JMB 25, 73–90; year given as 2005 or 2006): no open copy.
- **IBL / inquiry-oriented instruction:** yes, none randomised (F8): Laursen 2011/2014, Kogan and Laursen 2014, Reinholz 2022, Johnson 2020 (no open copy found).
- **Cambridge supervisions:** not searched.

## 4. Source table

Local paths are relative to the scratchpad /tmp/claude-0/-home-user-arche/fa61157e-b587-51dd-86c8-631bb30526bc/scratchpad/.

| Key | Citation | URL | Read label | Local file | Relied on |
|---|---|---|---|---|---|
| Davidovich2008 | Davidovich, Pushkar, Chekanov. *Matematicheskii analiz v 57-i shkole.* MCCME 2008 | old.mccme.ru//free-books//57/davidovich.pdf | read in part: preface, "Как мы учим", "О содержании курса", required-sheet comments pp. 90–99; sheets sampled | src/davidovich.pdf; src/S4/dav_front.txt, dav_all.txt, img/ | yes |
| KKB2015 | Kovaldji, Kanel-Belov. Listki i dialog. arXiv:1502.01893 | arxiv.org/abs/1502.01893 | read in full (mathematics of §5.4 skimmed) | src/kkb.txt | yes |
| Neretin2021 | Neretin. O Konstantinovskoi sisteme. arXiv:2110.03621 | arxiv.org/abs/2110.03621 | read in full | src/neretin.txt | yes |
| GK2010 | Golenishcheva-Kutuzova et al. *Elementy matematiki v zadachakh*, pt 1. MCCME | mccme.ru/free-books/yaschenko/v08book-08.pdf | read in part: pp. 5–13 | src/S4/gk2010_front.txt | yes |
| KS2021 | Konstantinov, Semenov. *Chebyshevskii sb.* 22(1) 413–446 | publications.hse.ru/pubs/share/direct/819787448.pdf | read in part: abstract, pp. 423–430 | src/S4/ks2021.txt | yes |
| Konstantinov2001 | Konstantinov. Rossiiskie matematicheskie klassy (dated 26.03.2001; cited by KS2021 as 2010 theses) | mccme.ru/teachers/articles/russmath.htm | read in full | src/S4/russmath.txt | yes |
| Glagoleva2004 | Glagoleva, extracts from "Gel'fand i shkola", *Kvant* 2004 no. 1 | belozersky.msu.su/images/potapovapdf/Gelfand-and-school.pdf | read in full (extract only) | src/S4/gelfand_school.txt | yes, flagged |
| Shen2023 | Shen. Izrail' Moiseevich Gel'fand. arXiv:2308.12128 | arxiv.org/abs/2308.12128 | read in part: VZMSh, books, seminar, entry problems; rest skimmed | src/S4deep/g.txt | yes |
| GelfandShen | Gelfand, Shen. *Algebra*. MCCME 2017 (authors' HAL deposit) | hal-lirmm.ccsd.cnrs.fr/lirmm-01486516/document | read in part: preface | src/S4deep/hal.txt | yes |
| Jones1977 | Jones. The Moore method. *AMM* 84(4) 273–278 | celebratio.org/Moore_RL/article/105/ | read in full | src/S4/jones1977.txt | yes |
| Laursen2014 | Laursen, Hassi, Kogan, Weston. *JRME* 45(4) (author MS) | colorado.edu/eer/sites/default/files/2024-09/LaursenIBLbenefits2014authorMS.pdf | read in part: methods, findings, discussion | src/S1/laursen2014.txt | yes |
| Laursen2011 | Laursen et al. Evaluation of the IBL Mathematics Project | colorado.edu/eer/sites/default/files/attached-files/iblmathreportall_050211.pdf | read in part: summary, pp. 16–18, §5.3 | src/S4/ibl2011.txt | yes |
| KoganLaursen2014 | Kogan, Laursen. *Innov. High. Educ.* 39, 183–199 | link.springer.com/content/pdf/10.1007/s10755-013-9269-9.pdf | read in part: design, L1 results, discussion | src/S4/kl2014.txt | yes |
| Reinholz2022 | Reinholz et al. *JRME* 53(3) 204–226 | par.nsf.gov/servlets/purl/10412957 | read in part: abstract, sample, results, discussion | src/S4/j2020.txt | yes |
| Johnson2020 | Johnson, Andrews-Larson, Keene, Melhuish, Keller. *JRME* 2020 | not found open | known only from Reinholz2022 and EvansDietrich2022 | — | flagged |
| EvansDietrich2022 | Evans, Dietrich. IBME reform unjustified. arXiv:2206.12149 | arxiv.org/abs/2206.12149 | read in part: abstract, intro, §§2.4–2.6 | src/S4deep/crit.txt | yes |
| Gerovitch2016 | Gerovitch. Creative discomfort. In Larvor (ed.), *Mathematical Cultures* 51–70 | cgp.ibs.re.kr/files/Gerovitch-2016-Creative-Discomfort.pdf | read in part: pp. 51–52, 61–65 | src/S4/gerovitch2016.txt | yes |
| Alekseev2004 | Alekseev. *Abel's Theorem in Problems and Solutions*. Kluwer | webhomes.maths.ed.ac.uk/~v1ranick/papers/abel.pdf | read in part: prefaces; likely unauthorised copy | src/S4/abel_front.txt | prefaces only |
| PolyaSzego1925 | Pólya, Szegő, preface (MacTutor extract) | mathshistory.st-andrews.ac.uk/Extras/Polya_Szego/ | read in full (extract) | src/S4/polya_szego.txt | yes |

## 5. Failed leads and refused fetches

- **Konstantinov 1966, "V matematicheskikh klassakh 7 shkoly"** (MGU, pp. 77–86): mathedu.ru fails TLS even with `--cacert /root/.ccr/ca-bundle.crt`, and one search found no mirror. **For the owner to fetch: the earliest primary account.**
- **Gelfand, Glagoleva, Kirillov, *Metod koordinat*, and *Funktsii i grafiki*:** available as djvu on math.ru (math.ru/lib/files/djvu/zaochn/b1_73.djvu). No djvu tool is installed, and the install was refused by the permission system. The prefaces are unread. **For the owner to fetch: the key text on a written preface for a learner with no teacher.**
- **Full Glagoleva 2004:** not found open. src/S4/kvant_glag.pdf is a JavaScript page.
- **Not read:** Smith (JMB 25), Yoshinobu and Jones (PRIMUS), Coppin et al. 2009, Karp and Vogeli, Johnson 2020.
- **Not found:** Mahavier 1999.
- **Lead corrections:**
  - Kogan and Laursen: volume 39, published online 2013; the issue number is unchecked.
  - Arnold's lectures were in 1963–64 at Moscow University's physics-mathematics school.
- **Searches this pass:** 7, all standard; none refused. One `apt-get` install was refused.
