# Readings

**The word.** On 22 December 2026 the owner chose *reading* for what this folder calls a development. Pages and new prose say "reading". The IDs (`dev.*`), this folder, most tools and the Lean paths keep the old word, and so does the older part of this file. A *lesson* stays what the [glossary](../../GLOSSARY.md) says: a reading as one student actually receives it. (`lean/Arche/Lessons/` holds certificates of atoms and has nothing to do with either.)

**Where a reading belongs.** The [plan of levels](../../docs/proposals/levels/README.md) gives every reading its question, its answer, its place in the order and its atoms. Write one only when its inquiry has a reviewed design there, and name the finished file under `exists`.

**Proposed format.** The first eight were written for the first inquiry ("uniform fibres", mapped in [docs/vision/level-2-map.md](../../docs/vision/level-2-map.md)). The format is the one the [gluing trial](../../docs/vision/gluing-trial.md) arrived at; the owner has not ruled on it and no schema validates it yet. Write a development only on a ticket.

A development is a sustained piece of exposition that cites atoms and carries its own prose ([glossary](../../GLOSSARY.md)). The source is Markdown with YAML front matter (`id`, `title`, `purpose`, `assumes`) and three line directives:

| Directive | Shows |
|---|---|
| `::atom <id>` | The atom's body |
| `::problem <id>` | A problem, with its solution atom folded away |
| `::check <name>` | An interactive check, read from `<id>/checks/<name>.yaml` |

Beside the source, a directory named by the development's ID holds what belongs to it alone:

- `checks/check-NN.yaml`: the checks, dependent atoms whose IDs extend the development's. Each records `about` (an atom, and optionally a step), `capability`, `form`, the question, the answer key under a key named by the form, an `explanation` shown after answering, and `lean` (the certificate's file, declaration, scope and status). They are never listed in a cluster.
- `mathematics.yaml`: every mathematical claim that the reading makes in its own prose and that no atom states, with its Lean certificate (R16 of [the vision](../../docs/vision/vision.md)). One entry per claim: `id` (`m1`, `m2`, …), `place` (the heading or the first words of the passage), `claim` (the statement, complete with its hypotheses) and `lean` (`path`, `declaration`, `scope`, as on a check). A worked number, or a step that only applies an atom already cited there, needs no entry.
- `proof-structure.yaml`: what the development observes about the proofs it shows and no atom holds. Steps, the hypotheses each step uses and technique spans now belong on the proof atom ([the contract](../CONTRACT.md)); a sidecar entry that an atom has taken over is deleted, not kept beside it.

The Lean certificates of the checks and of the claims in `mathematics.yaml` are under `lean/Arche/Developments/`. A certificate of a claim follows the argument in the prose. A unit of a higher level keeps the same file beside its own source.

To read one:

```sh
python3 tools/render_development.py library/developments/<id>.md
```

This writes `<id>.html` beside the source. The page loads its typesetting from a CDN, so it needs a network connection; with `--assets DIR` (holding marked 12.0.2 and KaTeX 0.16.11 files, see the tool's docstring) it inlines them and works offline. The HTML is a build product and is not committed.

**How good it has to be, and how it gets there.** Three passes by three sessions, draft, lift and spark, and then a check: [docs/quality](../../docs/quality/README.md). Its checklist is the bar. This file describes the form.

## The new form (prototype)

The owner asked on 22 December 2026 for a new way of writing these, to be refined on prototypes. The first two are `dev.grp.cosets.lagrange.equal-cosets` and `dev.grp.cosets.product-formula.ambiguity`; the others keep the old form until the owner says otherwise. How it looks is in [web/DESIGN.md](../../web/DESIGN.md), "A reading"; read it in the web app, since `tools/render_development.py` does not know these forms.

| In the source | On the page |
|---|---|
| `:::atom <id> \| <title>` … `:::` | The atom **in the reading's own words**. Its name is a link to the page with everything about it. |
| `[a phrase][^name]`, and `[^name]: …` below | A note in the margin beside the phrase. A line `![figure]` in it shows `<id>/figures/figure.svg`, or that figure of `library/drills/figures/`. |
| `:::pause` question `+++` answer `:::` | A question to stop at, with the answer folded. The answer may be left out. |
| `:::pause yes` or `:::pause no` | The same for a question of yes or no. The reader presses Yes, No or Not sure, and then the answer opens. The word names the right answer. |
| `::drills <pile>` | The pile of that name from `library/drills/<id>.yaml`, with its note in the margin |
| `:::note` text `:::` | A note in the margin that hangs on no phrase. It stands beside what comes next. Words in italics at its beginning are its heading. |
| `:::write <name> <size> \| <title>` question `+++` one good answer `:::` | A question to answer in writing. The size is `line`, `short` or `proof`; the answer may be left out. Write no hints ([why](../../docs/quality/questions.md)): the `+++ hint` of older texts goes when they are raised. The name never changes, for the reader's answer is kept under it. |
| `:::recall <name>` words `:::` | What the reader wrote under that name, shown again |
| `::proofs <name>` | The map of proofs described in `<id>/figures/<name>.yaml`. Every reading that gives more than one proof of a statement has one (the owner, 27 December 2026) |
| `::live <name> key=value …` | Something that computes in the page, from `web/components/study/objects.tsx`: `pairs` (all products of two subsets), `translates` (a subset of $\mathbb{Z}/n$, moved about), `counts` (the numbers of Sylow subgroups that an order allows) |

**What an adapted atom may do.** Leave out, reorder, rename, and choose the case the reading needs. It may not say more than its atom proves; if it has to, the library is missing an atom, so ask for it.

**How a reading goes.** It follows someone thinking, not a theorem being filed.

- Begin with something one can see, and let the question come from it. A definition arrives when it is wanted.
- At each fork say what the choices are and why this one is taken. Where a wrong turn teaches something, take it, and say what it taught.
- A statement may come after its proof. Where the argument is how one would find the statement, argue in prose, and let the statement gather what was found. Where a reader needs to know the aim first, state it first.
- When a proof ends, ask what it used and what it did not. When one seems too short, try it where the conclusion is false.
- Do not define again what a reading named under `needs` in the design has defined. Recall it in the margin in two or three sentences, with a link to its page, so that a reader who comes from elsewhere can go on. The page itself begins with its own question. (The owner, 24 December 2026.)
- Say each thing once. What a reader must remember, they meet again in words, not by number: "a coset can be named by any of its elements", never "condition (iii)".
- Speak of the mathematics. The page never mentions the library, its atoms, the reading itself, a book or a chapter.
- End with what to take away, as habits and not as a summary.
- Aim at half the length of the old form.

**Before you write**, run `python3 tools/begun.py <inquiry>`. It compares each question of the design with the readings in all open pull requests. What it calls begun in a pull request that is not yours you do not write; if that one seems abandoned, ask the owner. What it calls near you open and compare first. Then open a draft pull request with your first page, because work that is not pushed is invisible to the next writer. On 29 December 2026 eighteen readings were written twice.

**What good readings most often lacked.** The first comparison of 132 new readings with the 473 before them, on 29 December 2026, found these gaps:

- *The guess comes back to something.* More than half of the new pages never returned to the reader's guess, or said only "This was your guess". Say what it was right about, or ask it again about a new case.
- *The standard name.* A page may find an idea in its own words, but once it says how everybody else calls it: "automorphism", "path lifting", "associated prime". Without the name a student cannot look it up.
- *An example of the reader's own that returns.* Most pages had exactly one tool, met once. There is no such quota: none may be right, and one example met three times is worth more than three tools. A tool opens on a state in which something happens, and not on the picture that the text has just shown.
- *Explanations of drills.* "Wrong, because the order is 4" is not enough. Say what makes the wrong answer tempting, and what to look at next time.
- *Care in the sentences between the theorems.* Beginners read 55 more pages. They refuted hardly any framed statement, and on most pages a sentence before or after one: a takeaway, a bridge, a tip in the margin, "nothing else changes", "this works only here". Try each on the example that the page itself has just used.
- *The decisive step in the open text.* A fold may hold the calculation. If it holds the idea too, whoever leaves it closed has not seen the proof.
- *A way in and a way out.* Link at least one reading in the text where the thought touches it, and see to it that one other reading links here. If you add such a link to a text that is not yours, nothing else in it changes, and you record it with `tools/astra.py same`, as `AGENTS.md` says.

**Check the reading, not only the mathematics.**

1. `python3 tools/form.py` names the file and line of each mark that the site does not know; it must find none before a merge. `python3 tools/lint_readings.py <id>` finds references to things that are far off or not on the page, talk about the library, books, repeated sentences, lists that run along a line, a guess that is not answered, Yes and No under a question that they do not answer, and a page that no other page links to.
2. Give the page to a fresh reader, an agent that has not seen the source, as screenshots of one screen each, to be read in order and never turned back. Tell it what a reader of this page knows. It reports each word used before it is explained, each place where it was lost, each question with a second honest meaning, each sentence that it can refute, the name under which it would look the subject up, and what stuck. One such reading of three merged pages found six sentences to repair, and all three pages lacked a standard name. If an inquiry has many readings, do this at least for its first and its hardest, and look for the same faults in the others.
3. Look at it at 1440, 1100 and 390 px. Nothing scrolls sideways. A displayed formula wider than the column hides its end, often the part that the next sentence uses: `node scripts/wide.mjs http://localhost:3190 <id>`, in `web/` with the site running, finds these at 1280 px. Break them over two lines.
4. In a map of proofs, read each strut as a claim: what stands lower must suffice for what stands on it. "The products agree when" does not carry a count that needs "exactly when".

**Before you merge.** Whoever reviewed the mathematics, or another reader who did not write it, reads each corrected passage again, since a correction can bring a new fault. The pull request says who read what, whether the corrections were read again, and which pages a beginner has read. It also answers in a line or two each:

- Is this better than what stood here before, or in an open pull request on a near subject? Where is it weaker?
- What does it hold that no other reading does, and what do others hold that it should take up or link?
- What would a student still miss after it?

## What the reader takes in hand

**Every reading, old and new, gets this form** (the owner, 27 December 2026). A reading that has it says so in its front matter, `raised: 2026-12-27`, with the day on which it was finished. Without that line it is not shown to the owner as waiting for them. A second line, `mathematics-changed: yes` or `no`, says whether Astra has to read it again. How to raise one: [docs/agents/raising-readings.md](../../docs/agents/raising-readings.md).

The rule behind all the parts: the reader moves something and the text answers. Nothing plays by itself. The first examples are `dev.ana.contract.banach.repeating-a-step` and `dev.cat.products.comparison.known-by-arrows`, and smaller ones `dev.set.maps.composite.the-way-back`, `dev.lin.svd.axes.cross-on-rubber` and `dev.grp.actions.cauchy.rotating-tuples`. The owner ruled on each part on 26 December 2026.

| In the source | On the page | Where it belongs |
|---|---|---|
| `::live <area>/<name> key=value …`, the tool `web/components/study/hands/<area>/<name>.tsx` | Something the reader changes, as wide as the text and its margin. The values are handed to the tool. Best is an example of the reader's own that later parts of the text speak of again. | Where the mathematics gives the reader something to move |
| `:::live <area>/<name>` sentences `:::` | Sentences whose numbers can be pulled. The page shows the sentences as written until it has come alive. | Where the first example is a computation |
| `:::figure <name>` caption `:::` | A picture across text and margin | Where the picture carries the thought. Small pictures in the margin remain, and most pictures are small. |
| `::bench <atom>`, or `::bench <atom> carry` | The proof on the bench, described in [library/pages](../pages/README.md). With `carry` its lines can also say what they mean for the reader's own step. | First of all on the page of the theorem. In a reading only where the story needs it. |
| `::worlds statement`, `::worlds proof` | One statement, and one proof, told in several settings, from `<id>/worlds.yaml`. The setting that the reader chooses for one is kept for the other. | Only where the settings are truly cases of one thing, and each telling is exact by itself |
| `:::aloud`, rows `$sign$ \| words`, `:::` | A note in the margin, "Read it as": how one says the sign out loud. Words only, no sound, and no explanation of what the sign means. | Rarely: where a really new sign is introduced, or one whose reading cannot be guessed. Never for signs like $q^n c$ or $f : X \to Y$; at most three rows in a reading |
| `<id>/again.yaml` | A choice under the title, "Come back to it": each part folds to one question, with something to compare with, and opens on demand | Every reading that is worth coming back to. A question asks for the idea of its part, not for a detail. |

`again.yaml` is a list of `part` (a heading, exactly), `ask` and `say`. `worlds.yaml` has `steps`, the names of the steps of the proof, and `worlds`, each with `name`, `says`, perhaps `so`, and `proof`, one text for each step; what changes from world to world stands in bold.

The text must read whole without any of this. New sentences that assert mathematics are entered in `mathematics.yaml`, those of a tool or a YAML file too. `python3 tools/hands.py` checks the forms. Signs that say what they stand for when touched were tried and turned down.

## Writing a development

These rules differ from the ones for atoms in `AGENTS.md`, and win for this work.

- **Branch and pull request.** Branch from the inquiry's integration branch named in your ticket (for the first inquiry, `origin/claude/inquiry-uniform-fibres`), and open the draft pull request against that branch, not `main`.
- **Who writes what.** Opus 5.6 writes the development. The certificates of the drills and of the claims in `mathematics.yaml` are written by Opus 5.6 subagents in the writer's session, briefed as in [docs/agents/lean-check-brief.md](../../docs/agents/lean-check-brief.md); the writer reads each Lean statement against its drill or claim and builds the files. GPT-6.3 Astra reviews the mathematics on the pull request, and the writer answers each item there.
- **Voice.** A good textbook for a mathematically serious adult: patient, exact, motivated. There is a current question and a memory of what came before, and a definition is withheld until it is wanted. The prose is yours; in the old form atoms are shown as they stand, and in the new form they are told in the reading's words.
- **Say no more than the atoms prove.** Every error the first reviews found was in the writer's own prose or a check's explanation: "need not" turned into "does not", a claim about later developments, a qualification dropped. Each sentence of yours that asserts mathematics is either an atom's statement, or is argued where it stands and entered with its certificate in `mathematics.yaml`.
- **Drills.** A reading is written together with its drills, in the same pull request (next section). They replace the checks of the old kind. Write no new files in `checks/`.
- **Atoms are not yours to edit.** Where an atom needs changing or is missing, open one issue, "Atom requests from <development id>", and work around the gap in prose. Requests are triaged before anything is written ([an example](../../docs/commissions/uniform-fibres-atoms-round-2.md)).
- **When an atom you show is edited**, the editor brings your development into line in the same pull request; `python3 tools/lint_atom_edits.py` lists the developments each changed atom is shown in.
- **Before the pull request:** render the page and answer each drill right and wrong; run `python3 tools/drills.py`, the validators in `AGENTS.md` and the Lean build of your files. The pull request puts judgement calls first, then the mathematics you added in prose, then each place the format was awkward. Your full report goes on the pull request; a note to a coordinating session carries the link.

## Drills, notes and pictures

The owner ruled on 24 December 2026, after the prototype on cosets: every reading gets such drills, everything is illustrated, teaching notes are always on in the margin, and everything is certified in Lean and reviewed by GPT-6.3 Astra. The file format is in [library/drills/README.md](../drills/README.md); [the proposal](../../docs/proposals/mastery/README.md) shows the first reading done this way, with the reason for each drill.

**Finding the drills.** Read the page as a learner would and stop wherever one may stall, guess wrong or believe too soon. A drill stands where you can name the wrong belief. Then:

- repeat only a tool, in this reading perhaps one, and make that one a family with changing numbers;
- after a tool is proved, show once what a master sees with it, then take the help away step by step;
- ask for a guess early, and show it again after the proof;
- after a proof, change a number or a hypothesis and ask which line breaks;
- once, let the reader make an example, if a program can test any answer;
- end with one proof from memory, and with problems that test what the reading promises.

**Two questions for the placement.** Name in [library/placement](../placement/README.md) two questions that somebody who has this reading can answer on another day, without the page, and hardly anybody else can. They may be drills of the page if their words stand alone.

**Where they are written.** In `library/drills/<reading id>.yaml`, in piles, and a line `::drills <pile>` where each stands in the text. Every drill has its marks.

**The old checks.** One that still teaches something becomes an entry `check: <id>` in a pile and keeps its file, its id and its certificate. One that only asks the reader to recall what stands a few lines above is left out of the piles.

**Teaching notes.** A note on why a pile stands where it does is the pile's `note`. A note that hangs on a phrase is a margin note `[a phrase][^name]`, as before; any other is a `:::note`. All are always shown. On a narrow screen a note follows its paragraph.

**Pictures.** Each idea that can be seen is drawn: the opening example, each construction, each count, each counterexample. Look at every note and long explanation and ask whether a picture would carry it.

**Yes, no, not sure.** Write `:::pause yes` or `:::pause no` where the question is naturally answered so. Other pauses stay as they are.

**A guess, and the last proof.** Ask for the early guess with `:::write guess line`, and show it again after the proofs with `:::recall guess`. End with one proof in writing, `:::write … proof`.
