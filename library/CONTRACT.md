# How a new atom is written

This is the working form of the gluing contract (second draft, in [docs/vision/gluing-trial.md](../docs/vision/gluing-trial.md)). The contract is **Proposed**, not ruled: it is what new atoms follow until a development shows it wrong. The schema accepts every field below as optional, so the inherited catalogue stays valid. A new atom, and an inherited atom when it is edited for a development, carries all that apply to its kind. `tools/validate_atoms.py` checks what is marked "checked".

## Every atom

| Field | What it holds | Checked |
|---|---|---|
| `title` | A plain title, a few words, no final full stop. A reader sees it wherever the atom is referred to. | One line, no full stop. |
| `gist` | One sentence saying what the atom establishes or is for, in words the body does not open with. A problem's title and gist name its subject and keep its answer. | One line; needs a `title`; differs from the body's first sentence. |
| `body` | The mathematics, standing alone. It does not open with its own heading, since the title is a field. | No opening heading when `title` is present. |
| `parts` | The parts of a longer body, in order: `id`, `title`, and, where there is one, a `reason` that is true of this part of this atom and of no other. A reason that would fit any atom is left out. Each part begins at a line of the body holding its title alone in italics, such as `*The idea*`. A development may show one part without the others. | Every part has its heading line, in order. |
| `requires` | Each prerequisite as an atom, a capability and a reason particular to this atom: what the reader does with the prerequisite here. The capability is one of `read`, `state`, `recognise`, `apply`, `select`, `reconstruct`, `explain`, as defined in the gluing trial. What to list and what to leave out: [PREREQUISITES.md](PREREQUISITES.md). | The atom resolves. |

Rules for the body:

- **No reference to position or to a page.** No "above", "below", "Exercise 6", "the previous proof". Mention another atom only as `[[atom-id]]`, which the reader shows as that atom's title. Where a theorem has several proofs, call each by its established name if it has one or by what it does ("the counting proof"), never "Proof A" or "Proof B". In an atom with a `title`, every such reference must resolve.
- **A statement names its hypotheses before its conclusion.**
- **A list is set as a list**, with (a), (b), (c) each on its own line.
- **A proof has one `$\blacksquare$`, where its argument ends.** Only a last part `remarks` may follow it.
- **One letter means one thing** within an atom.
- **A longer atom is divided into parts**, and each part or step opens by saying what it does.
- **The prose is for a learner**: a serious adult meeting the idea for the first time. It is patient and exact, and it gives the reason for a step before the step. It is never chatty.

## Proofs and solutions

| Field | What it holds | Checked |
|---|---|---|
| `steps` | The steps in order: `id`, an optional `title`, and `output`, which is a statement of what the step establishes, not a description of activity. `after` lists the steps it depends on. In the body a step begins `*Step n.*` followed by the sentence saying what it establishes. | IDs unique; `after` names earlier steps. |
| `hypotheses` | Each hypothesis of the statement proved, with `used_in`: the steps whose own argument uses it, directly or through a result the step cites. A hypothesis that is not used has `used_in: []` and a `note` saying so. | Steps exist; an unused hypothesis has a note. Needs `steps`. |
| `techniques` | Each technique the proof turns on: `atom`; `citation`, a sentence that says what plays which part here; `distance`, from 1 (a model of the technique) to 3 (the likeness must be looked for); and `span`, which is `whole`, one step `[s3]`, or a range `[s1, s3]`. Spans may nest and overlap. The rules are in [techniques/README.md](techniques/README.md). | A span names real steps and a technique atom; `distance` is 1, 2 or 3. |

The usual parts of a proof are `idea`, `argument` and, where there is something to say, a last part `remarks` (what the proof did not use, how it compares with another, what it leaves open), which comes after the square. Step ids follow the order of the body, and a note or citation names a step by its id. A comparison may end with a part `reach`, with the title "How far it reaches", which says what else the idea proves; a part `stops`, "Where it stops", may follow it. The theorem's page shows both as a section of its own, and the rest of the comparison folded. A solution opens with a part `answer` that states the answer to every part of its problem; the argument follows.

## Techniques

What a technique is, when it earns a page, and the form of the page: [techniques/README.md](techniques/README.md).

| Field | What it holds | Checked |
|---|---|---|
| `grain` | `setup`, `strategy`, `tactic`, `move` or `chain`. | Technique atoms only. |
| `components` | The smaller techniques it is made of, in order where order matters. The broader techniques it belongs to follow from other atoms' `components` and are not written twice. | Each is another technique atom. |

The contract's draft called this second field `parts`. It is `components` here because `parts` names the parts of a body.

## Problems

| Field | What it holds | Checked |
|---|---|---|
| `exercises` | The atoms the problem trains, each with a capability from the seven. | The atom resolves; the capability is one of the seven. |
| `cue` | `named` if the problem says which method to use, `hinted` if it points towards one, `unnamed` otherwise. | Problem atoms only. |
| `difficulty` | Where the difficulty lies: any of `notation`, `length`, `idea`, `coordination`. | Problem atoms only. |

## Editing an existing atom

An edit adds structure around an argument and keeps the argument. The earlier body was written for a learner, and its sentences of motivation, its reasons and its citations are the content.

1. **Do what the commission's entry asks.** Anything more (a new route, a rewritten example, a shorter proof) is a separate change with its own entry in the pull request.
2. **Keep the prose.** Put headings, steps and parts around the existing sentences. Where the new body is shorter, the pull request says what moved and to which atom.
3. **Keep what the atom is for.** A definition whose content has moved to another atom still says in one sentence what it defines, and then points.
4. **Derive `hypotheses` from the new steps.** Read each step as it now stands and record what it uses. A table carried over from a development's sidecar describes the old division of the proof.
5. **Open what you cite.** A sentence saying another atom shows, explains or uses something is written with that atom open, and says what is there.
6. **Read the atom where it is shown.** Each development that shows or cites the atom (the lint lists them) is read after the edit, and its prose, checks and sidecar are brought into line in the same pull request.
7. **Keep step and part ids that are cited.** A new step takes a new id, placed in the order of the body.

`python3 tools/lint_atom_edits.py --base <the branch you started from>` compares every atom you changed with its earlier version. Fix its errors. An atom the body mentions for the first time is linked: in `requires` if the reader needs it, in `relations` if it is a neighbour. Answer each of its review findings in the pull request under "Edit lint": what changed and why it is right.

## An example

```yaml
id: grp.example.claim.proof-by-translation
kind: proof
cluster: example
status: draft
proves: grp.example.claim
title: Proof by translating to the identity
gist: Move the question to the identity, where [[grp.example.lemma]] answers it.
body: |-
  *The idea*

  Nothing in the claim singles out a point, so it is enough to prove it at the identity.

  *The argument*

  *Step 1.* The claim at $g$ follows from the claim at $e$. Left multiplication by $g$ is a bijection of $G$ …

  *Step 2.* The claim holds at $e$. By [[grp.example.lemma]] … $\blacksquare$
parts:
  - {id: idea, title: The idea}
  - {id: argument, title: The argument, reason: It carries out the reduction the idea describes.}
steps:
  - {id: s1, title: Reduce to the identity, output: The claim at g follows from the claim at e.}
  - {id: s2, title: Settle the identity, output: The claim holds at e., after: [s1]}
hypotheses:
  - {hypothesis: H is a subgroup of G, used_in: [s2]}
  - {hypothesis: G is finite, used_in: [], note: Not assumed; the argument never counts.}
techniques:
  - {atom: tech.translate-to-the-identity, citation: "Multiplying by $a^{-1}$ turns the coset $aH$ into $H$, where the question is easy.", distance: 1, span: [s1]}
```

Checks are not atoms of the catalogue. They are stored with their development; see [developments/README.md](developments/README.md).
