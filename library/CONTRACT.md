# How a new atom is written

This is the working form of the gluing contract (second draft, in [docs/vision/gluing-trial.md](../docs/vision/gluing-trial.md)). The contract is **Proposed**, not ruled: it is what new atoms follow until a development shows it wrong. The schema accepts every field below as optional, so the inherited catalogue stays valid. A new atom, and an inherited atom when it is edited for a development, carries all that apply to its kind. `tools/validate_atoms.py` checks what is marked "checked".

## Every atom

| Field | What it holds | Checked |
|---|---|---|
| `title` | A plain title, a few words, no final full stop. A reader sees it wherever the atom is referred to. | One line, no full stop. |
| `gist` | One sentence saying what the atom establishes or is for. | One line; needs a `title`. |
| `body` | The mathematics, standing alone. It does not open with its own heading, since the title is a field. | No opening heading when `title` is present. |
| `parts` | The parts of a longer body, in order: `id`, `title`, and a `reason` saying why the part comes where it does. Each part begins at a line of the body holding its title alone in italics, such as `*The idea*`. A development may show one part without the others. | Every part has its heading line, in order. |
| `requires` | Each prerequisite as an atom, a capability and a reason. The capability is one of `read`, `state`, `recognise`, `apply`, `select`, `reconstruct`, `explain`, as defined in the gluing trial. | The atom resolves. |

Rules for the body:

- **No reference to position or to a page.** No "above", "below", "Exercise 6", "the previous proof". Mention another atom only as `[[atom-id]]`, which the reader shows as that atom's title. In an atom with a `title`, every such reference must resolve.
- **A statement names its hypotheses before its conclusion.**
- **A list is set as a list**, with (a), (b), (c) each on its own line.
- **A proof ends with `$\blacksquare$`** and nothing after it.
- **One letter means one thing** within an atom.
- **A longer atom is divided into parts**, and each part or step opens by saying what it does.
- **The prose is for a learner**: a serious adult meeting the idea for the first time. It is patient and exact, and it gives the reason for a step before the step. It is never chatty.

## Proofs and solutions

| Field | What it holds | Checked |
|---|---|---|
| `steps` | The steps in order: `id`, an optional `title`, and `output`, which is a statement of what the step establishes, not a description of activity. `after` lists the steps it depends on. In the body a step begins `*Step n.*` followed by the sentence saying what it establishes. | IDs unique; `after` names earlier steps. |
| `hypotheses` | Each hypothesis of the statement proved, with `used_in`: the steps whose own argument uses it, directly or through a result the step cites. A hypothesis that is not used has `used_in: []` and a `note` saying so. | Steps exist; an unused hypothesis has a note. Needs `steps`. |
| `techniques` | Each technique used: `atom`, `citation`, and `span`, which is `whole`, one step `[s3]`, or a range `[s1, s3]`. Spans may nest and overlap. | A span names real steps and a technique atom. |

The usual parts of a proof are `idea`, `argument` and, where there is something to say, `remarks`.

## Techniques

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
  - {atom: tech.translate-to-the-identity, citation: Step 1, span: [s1]}
```

Checks are not atoms of the catalogue. They are stored with their development; see [developments/README.md](developments/README.md).
