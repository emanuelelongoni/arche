# Linguistics on Archē: a degree mapped, and a way to build it

**Status: 27 December 2026. Written by Opus 5.6 on the owner's request for a map of an honours Bachelor's and a Master's in linguistics, and a course of action from it. An Opus 5.6 subagent that had not seen the reasoning compared 183 of the 235 courses with their published descriptions and doubted every question of the outline; most of its corrections are in, and the rest is under [What is not known](#what-is-not-known). Nobody else has reviewed it. The choice of topics, the outline and the order are Opus 5.6's. The owner has not ruled on them, nothing here is a ticket. Four readings are written as a sample for the owner to judge, and no others.**

## The answer

Linguistics suits Archē, for three reasons. Its centre needs no knowledge from outside, only a language, which every reader has. Much of it can be checked: a rule can be run on every form it claims to explain. And the mathematics that departments teach their linguists (sets, logic, functions, automata, probability) is largely in the library already.

It also differs from mathematics in one way that decides the design. **A page of linguistics does not end in a proof. It ends in an account that explains some facts, fails on others, and has rivals.** So the seven levels stay, and what they are made of changes: see [the scheme](#the-seven-levels-for-a-science-of-examples).

The map has 89 topics and the outline has 10 treatises with 52 inquiries and 185 readings. The proposal is to write **one inquiry of four readings first**, on the question *Which words like "every" can no language have?*, and nothing more until the owner has judged it.

| File | What it holds |
|---|---|
| [table.md](table.md) | Every topic: where it is taught, its place in the outline, the mathematics the library has and lacks |
| [plan.md](plan.md) | The outline: treatises, inquiries, readings, and what is disputed in each |
| [courses.txt](courses.txt), [topics.txt](topics.txt), [plan.yaml](plan.yaml) | The sources of both. `python3 docs/proposals/linguistics/build.py --write` makes the pages again and finds what does not fit |

## What was compared

| Department | Source | Read |
|---|---|---|
| MIT | [Subject listing 24, 2026–27](https://catalog.mit.edu/subjects/24/) | 61 courses. Three only refer to another department's page, and a few say little more than their title |
| Edinburgh | [Language Sciences, 2026–27](https://www.drps.ed.ac.uk/26-27/dpt/cx_sb_lasc.htm) | 101 course pages, 62 courses once the undergraduate and the graduate form are joined. Dissertations and guided research are left out. Several courses are listed as not run this year |
| Cambridge | [Tripos papers](https://www.mmll.cam.ac.uk/prospective-students/undergraduate/undergraduate-papers/linguistics-papers), [MPhil courses](https://www.mmll.cam.ac.uk/prospective-students/postgraduate/mphil-course-information/lls/michaelmas-courses) and [seminars](https://www.mmll.cam.ac.uk/prospective-students/postgraduate/mphil-lls/lent-term-seminars) | 29. Three papers are listed but not offered in 2026–27, and two seminars have a title only |
| Oxford | [Graduate handbook 2025–26](https://www.ling-phil.ox.ac.uk/files/lpp_graduate_handbook%202025-26%20VER%201.2.pdf); [undergraduate handbook](https://www.ling-phil.ox.ac.uk/files/undergraduate-studies-handbook.pdf) | 25. **The undergraduate handbook is from 2016–17**, the newest found |
| UCLA | [General catalogue 2026–27](https://catalog.registrar.ucla.edu/course/2026/LING180) | 58 courses. The full list was not open to us, so courses may be missing |

The British [subject benchmark for linguistics](https://dera.ioe.ac.uk/id/eprint/40196/2/sbs-linguistics-23_Redacted.pdf) of 2023, which says what an honours graduate should know and be able to do, was read as a check on the whole. Its core (phonetics, phonology, morphology, syntax, semantics, pragmatics) is covered. It also names fields that these five departments hardly teach and this plan leaves out: stylistics, critical discourse analysis, forensic, clinical and educational linguistics, lexicography, translation.

A topic is called BA if one undergraduate course among these teaches it, and MA otherwise, so many BA topics are hard. A topic that we only guess from a course's title is marked "perhaps" in the table and not counted. Not compared: departments outside Britain and the United States. Leiden's guide could not be read. Its strength is the description of little-known languages, and that is where this map is most likely to be thin.

## What the map shows

**The core is agreed.** Sounds, words, sentences, meaning and use, then change, variation, acquisition and typology: 21 topics are taught by all five departments and 37 by at least four.

**The schools differ in theory more than in topics.** Cambridge says that its syntax paper keeps to one model, Principles and Parameters; Edinburgh also has a course on usage-based linguistics; MIT and UCLA each have one that compares theories. Archē shows the positions and rules on none, so phenomena come first and theories are set side by side on the same sentences.

**Mathematics is close, and mostly there.** 34 of the 89 topics rest on mathematics that the library holds, and 31 need some that it lacks. UCLA's *Mathematical Structures in Language* covers logic, sets, functions, relations and trees, and its second part generalised quantifiers, lattices and formal languages.

**Three things a department does that a website cannot:** put a student in a room with a speaker of an unknown language, run a laboratory, and supervise a thesis. The plan has a partial answer to the first two and none to the third.

**Left out on purpose:** language teaching and applied linguistics as a profession, and programming as a course. Language disorders are explained, never diagnosed. **Placed elsewhere:** philosophy of language and speech acts are in the philosophy map. The history of English and of other languages, and the structure of one language, become portraits (below).

## The seven levels, for a science of examples

Three schemes were considered.

1. **The levels exactly as in mathematics.** Then an atom is a statement with a proof, and most of linguistics has none. Accounts would be dressed up as theorems.
2. **A scheme of its own**, by language or by theory. It would cut linguistics off from the mathematics and the philosophy it shares pages with.
3. **The same levels, with other contents at three of them.** This is the proposal.

| Level | In mathematics | In linguistics |
|---|---|---|
| 0 Atom | Statement, proof, definition | Definition, and four new kinds: **example, pattern, account, finding** |
| 1 Reading | One question, answered | One problem: facts the reader tries to explain before anyone explains them |
| 2 Inquiry | Readings round one question | The same, with rival accounts tested on the same facts |
| 3 Treatise | One argument | One argument |
| 4 Subject | A tree | One tree, *Language*, beside *Logic and sets* and philosophy |
| 5 Arc | One idea through several subjects | **A portrait: one language through the treatises**, from its sounds to its history, with gaps where nothing is known. Arcs of ideas stay too |
| 6 Atlas | All subjects, turned by a question | **The map of the world's languages, turned by a question**: where does the verb stand, which languages have tone? |

The last two answer a real gap. Every department teaches the structure or the history of some single language, and no inquiry can hold that, since a language is not a question. It is what holds the questions together.

### The four new kinds of atom

- An **example** is a form from a named language and variety, kept in layers: the form and its translation; what kind of evidence it is (found in a text or a recording, judged by speakers and by how many, made up by an author); the source with its page; and apart from these the analysis, the cuts, glosses and names such as "subject", with the name of whoever made it.
- A **pattern** is a general statement about examples: "in this language every suffix agrees with the last vowel". It names its range and its known exceptions. A pattern across languages also says how its terms were compared and who did the coding, since a "subject" in two grammars need not be the same thing.
- An **account** explains patterns: a rule, a structure, a principle. It says whose it is, what it predicts, and what would count against it.
- A **finding** is a result of an experiment or a count: the question, the number of people or words, the result, and later attempts to repeat it.

Their links are the heart of the matter. An example *supports* or *contradicts* a pattern; an account *predicts* an example, or says that it is not its business and why; two accounts are *rivals*.

**The strongest objection to this scheme** is that examples are not neutral. To cut a word and name its pieces is already to take a side, and rivals dispute which facts are theirs to explain. A table of who explains how much could hide a ruling. Hence the layers of an example, the right of an account to decline a fact, and a rule: no page adds up a score.

These are records beside the mathematical atoms, not a change to their schema. The format of the philosophy thread for sources (`sources.yaml`, checked by `tools/sources.py`) should be used for them if it fits.

### What stands behind a sentence

The report on fields beyond mathematics proposed five kinds of support: derivation, measurement, passage, recalculation, reported position. Linguistics needs all five and one more, the **attested form**. Each has its own check:

| Support | Example | Check |
|---|---|---|
| Derivation | On two things there are 65,536 possible relations between two sets, and 512 of them are conservative | Lean |
| Recalculation | These three rules in this order give exactly these forty forms | The rules are run by our own code on every form |
| Attested form | A sentence of Swiss German with its gloss | The source, opened, with page. This confirms that it was reported, not that speakers say it |
| Measurement | Children are taught two invented words, and we ask whether one is learned better | The paper, opened; repetitions looked for |
| Passage | What Saussure wrote | The text, quoted |
| Reported position | "For her, the pattern is a matter of use" | A record of the page where she says it |

An example that no source contains is marked as ours. In English or Italian the reader can judge it; in any other language we do not invent examples.

## What the reader does

A reading opens with facts and asks for a prediction. A small number of tools serve the whole subject, one or two in each treatise:

| Tool | What it does |
|---|---|
| The ear | Hear a sound, choose its symbol, see its picture. The reader's own voice is analysed on the device and never sent |
| The rule bench | Write rules, order them, run them on all forms. The forms they get wrong light up |
| The tree | Take a sentence apart; the tests for constituents answer |
| The meaning calculator | Put functions together until a sentence has a meaning, true or false in a small world |
| The comparison table | Line up related words, find the law, propose the ancestor |
| The map | Turn the world by one feature, and count in three ways: by language, by family and by region |
| The experiment | Take part first, see the published numbers afterwards |

The rule bench is the nearest thing to a proof checker. It cannot say that an account is true. It can say exactly which facts the rules cover. A bare list of all the forms would cover them too, so the bench also counts the rules and tests them on forms the reader has not seen.

A recorded or described language may stand in for a speaker. A simulated speaker may not: the answers would be invented.

## Material that may be used

Read at the source on 26 December 2026.

| Material | Terms |
|---|---|
| [WALS](https://wals.info/), [Grambank](https://grambank.clld.org/), [Glottolog](https://glottolog.org/), [APiCS](https://apics-online.info/) (creoles), [IE-CoR](https://iecor.clld.org/) (Indo-European cognates), [Lexibank](https://lexibank.clld.org/) | CC BY 4.0. Free to use with credit |
| [PHOIBLE](https://phoible.org/) (sound inventories) | CC BY-SA 3.0. Keep derived data apart, under the same terms |
| [Chart of the phonetic alphabet](https://www.internationalphoneticassociation.org/content/ipa-chart) | CC BY-SA 4.0 |
| [Universal Dependencies](https://universaldependencies.org/), over 200 treebanks in over 150 languages | Each treebank has its own. Of nine whose terms we could read, four allow every use with credit and five, Italian and Latin among them, forbid commercial use |
| [TalkBank and CHILDES](https://talkbank.org/0share/rules.html) (talk, children) | Non-commercial; no republishing of media without permission; none of it may go into a language model. **Cite the studies, do not use the recordings** |
| [MIT OpenCourseWare](https://ocw.mit.edu/courses/24-903-language-and-its-structure-iii-semantics-and-pragmatics-spring-2005/) | CC BY-NC-SA 4.0. Link, do not take over |
| DoReCo (recordings of 53 languages) | Its site did not answer. To be read before use |

Paid credits on Archē could turn "non-commercial" into "forbidden". So the plan uses only material free for every use.

**Linguistics in Lean already exists.** [Linglib](https://github.com/linglib-community/linglib) is an Apache 2.0 library of 2,178 Lean files on 26 December 2026, with a file for each of some 440 published studies. Its own description says that most of the code was written with AI assistance and needs further discussion. It is on Lean 4.37.1, and ours is on 4.37.0. It is a place to look for a formulation and to compare, not an authority: that its files compile says nothing about whether they render the papers rightly.

## Course of action

**Step 0. The owner reads this map** and says whether the scheme is right.

**Step 1. One inquiry, four readings:** [Which words like "every" can no language have?](plan.md#quantity) It is chosen because it contains every kind of support at once, in a small space.

- *A theorem.* A word like "every" relates two sets. On $n$ things there are $2^{4^n}$ such relations, and $2^{3^n}$ of them are conservative: whether "every A is B" holds depends only on the As and on which of them are Bs. The proof is short, and the first reading on sets is all it needs.
- *A claim about all languages.* The words that linguists count as determiners are said to be conservative without exception. Possible exceptions are discussed, and the reader sees them.
- *Experiments that disagree.* Hunter and Lidz reported in 2013 that children learn an invented conservative word more easily than one that is not. [Spenader and de Villiers](https://slpl.science.uva.nl/AC/AC2019/uploaded_files/inlineitem/Spenader_and_de_Villiers_Are_conservative_quantifie.pdf) ran four experiments, with adults and with children, and did not find it. Later studies with adults report the advantage again: [Knowlton, Trueswell and Papafragou](https://platform.openjournals.nl/PAC/article/download/21748/23450/53448) in 2022, and [Ramotowska, van Maanen and Szymanik](https://doi.org/10.1016/j.cognition.2026.106523) in 2026.
- *Rival explanations*, by learning, by grammar and by communication, set side by side.

**A first version of these four readings is written** (27 December 2026), after the owner chose this inquiry as the sample. They begin with [What does "every" say about two sets?](../../../library/developments/dev.ling.quantity.every.who-swims.md) They stand on fourteen mathematical atoms, and every passage they take from a text is recorded with its quotation in a `sources.yaml` beside the page. A reader who saw the source and the page, but not our paraphrase, compared each passage. Two tools were built, one that shows which sentences notice a change and one that teaches the reader an invented word.

The four new kinds of record were *not* tried as files of their own. The examples, the claim, the explanations and the experiments stand in the pages, and only the passages are records. Whether they should become records is easier to decide after the sample has been judged.

**Step 2. A second inquiry from the other end:** [What do you know about words you have never met?](plan.md#new-words) Hardly any mathematics, only sounds and words, with the rule bench. If the form works for both, it works for the subject.

**Step 3. Meanwhile, as ordinary mathematics,** the atoms that linguistics lacks can be written under the rules that exist, since they are theorems: relations between sets and how many are conservative; grammars beyond context-free ones; Lambek's calculus; finite machines that rewrite words; learning a language from examples; semilattices of parts. The inquiry [How much memory does a language need?](plan.md#memory) continues `finite-memory`, which is designed and has no reading yet.

**Step 4. The way in,** after the owner's judgement of steps 1 and 2: `mouth`, `one-sound`, `pieces`, `hidden-tree`, `compose`, `not-all`, `regular-change`, `map-of-languages`, `order-of-words`, `child`. Ten inquiries from the first eight treatises, 37 readings. They would be a first course by themselves.

**Step 5. The first portrait and the map.** One language carried through what step 4 has opened. Then the rest of the outline, growing three to five times after each success, as [the course of our work](../course-of-work.md) has it.

Read in the order of a degree, the outline looks like this:

| Stage | Inquiries |
|---|---|
| First year | the ten of step 4, with `judgement` |
| Second year | `vowel-wave`, `new-words`, `hidden-steps`, `beat`, `paradigm`, `word-sense`, `who-does`, `displaced`, `who-is-she`, `quantity`, `who-is-meant`, `ancestor`, `grammar-grows`, `who-says`, `second` |
| Third year | `tiers`, `constraints`, `scope`, `when`, `granted`, `talk`, `sign-language`, `field`, `writing`, `contact`, `whose-language`, `next-word`, `slips`, `brain`, `thought`, `origin`, `memory`, `thinkers`, and a portrait |
| Master's | `silent`, `rival-syntax`, `if-must`, `how-many`, `learnable`, `parse`, `machine-knows`, `what-is-known`, a second portrait, and a question of the reader's own |

The table goes by what each inquiry needs, not by the BA and MA of the topic table: `parse` or `learnable` may have an introductory course somewhere and still need two inquiries before it.

`quantity` is written first because it tests the form, not because it is where a beginner starts. Its readings must therefore explain the few words they need.

### Languages for the portraits

A portrait needs a language with an open description, recordings that may be used, and a family and build unlike the others. Candidates to be examined, none of them checked yet: English with its history, which four of the five departments teach, Latin or Ancient Greek (shared with the history of thought), Italian, Turkish, Mandarin, Swahili, Finnish, a Semitic language, a language of Australia or the Americas with the consent of its speakers' own institutions, and a sign language.

## Borders with philosophy

Agreed with the thread that maps philosophy, 26 December 2026. Every inquiry has one home, and the other map lists it as borrowed.

- **Philosophy** when the question is what meaning, reference or truth is: sense and reference, descriptions, names, meaning and intention, rule-following, translation, speech acts, belief reports, vagueness.
- **Linguistics** when the question is which pattern actual sentences show and which theory predicts it: composition, quantifiers, scope, tense, plurals, how presuppositions survive, experiments on implicature, discourse, politeness.
- **Both names on it:** language and thought (our addition, to be agreed), conditionals and modality, indexicals, what is said against what is suggested, and what a linguistic theory is a theory of, whose home is linguistics.

Logic beneath both belongs to the mathematical library.

## What is not known

- **No fact in the outline has been checked for a page.** Questions such as "What do the vowels of a Turkish word have in common?" come from general knowledge of the subject. Before a page is written, every example and every position is taken from an opened source.
- **Courses were joined to topics by one reader** from short published descriptions. A course teaches more than its description says. The second reader found 36 of 183 courses in need of correction, mostly a topic left out. The 24 that it named are corrected. About twelve that it did not name are still to be found, and 52 courses have been read once only.
- **The counts of mathematics in the library** use patterns of names. They show size, not that the right theorem is there.
- **Some topics are disputed in public life**: standard and dialect, language and gender, language policy. The rule stands: the positions, their reasons, and no verdict.
- **Language models change quickly.** Pages on them carry a date and are read again or taken down.

## For the owner to decide

1. Whether the scheme (four new kinds of atom, portraits, the world map) is right.
2. Whether step 1 may begin, and with which of the two inquiries.
3. Which languages deserve a portrait first.
