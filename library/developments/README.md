# Developments

**Proposed format.** Eight developments stand here, written for the first inquiry ("uniform fibres", mapped in [docs/vision/level-2-map.md](../../docs/vision/level-2-map.md)). The format is the one the [gluing trial](../../docs/vision/gluing-trial.md) arrived at; the owner has not ruled on it and no schema validates it yet. Write a development only on a ticket.

A development is a sustained piece of exposition that cites atoms and carries its own prose ([glossary](../../GLOSSARY.md)). The source is Markdown with YAML front matter (`id`, `title`, `purpose`, `assumes`) and three line directives:

| Directive | Shows |
|---|---|
| `::atom <id>` | The atom's body |
| `::problem <id>` | A problem, with its solution atom folded away |
| `::check <name>` | An interactive check, read from `<id>/checks/<name>.yaml` |

Beside the source, a directory named by the development's ID holds what belongs to it alone:

- `checks/check-NN.yaml`: the checks, dependent atoms whose IDs extend the development's. Each records `about` (an atom, and optionally a step), `capability`, `form`, the question, the answer key under a key named by the form, an `explanation` shown after answering, and `lean` (the certificate's file, declaration, scope and status). They are never listed in a cluster.
- `proof-structure.yaml`: what the development observes about the proofs it shows and no atom holds. Steps, the hypotheses each step uses and technique spans now belong on the proof atom ([the contract](../CONTRACT.md)); a sidecar entry that an atom has taken over is deleted, not kept beside it.

The Lean certificates of the checks are under `lean/Arche/Developments/`.

To read one:

```sh
python3 tools/render_development.py library/developments/<id>.md
```

This writes `<id>.html` beside the source. The page loads its typesetting from a CDN, so it needs a network connection; with `--assets DIR` (holding marked 12.0.2 and KaTeX 0.16.11 files, see the tool's docstring) it inlines them and works offline. The HTML is a build product and is not committed.

## Writing a development

These rules differ from the ones for atoms in `AGENTS.md`, and win for this work.

- **Branch and pull request.** Branch from the inquiry's integration branch named in your ticket (for the first inquiry, `origin/claude/inquiry-uniform-fibres`), and open the draft pull request against that branch, not `main`.
- **Who writes what.** Opus 5.6 writes the development. The check certificates are simple and are written by Sonnet 5.6 subagents in the writer's session, briefed with [docs/agents/lean-check-brief.md](../../docs/agents/lean-check-brief.md); the writer reads each Lean statement against its check and builds the files. Lean beyond a check goes to Codex. GPT-6.3 Astra reviews the mathematics on the pull request, and the writer answers each item there.
- **Voice.** A good textbook for a mathematically serious adult: patient, exact, motivated. There is a current question and a memory of what came before, and a definition is withheld until it is wanted. The prose is yours; atoms are shown as they stand.
- **Say no more than the atoms prove.** Every error the first reviews found was in the writer's own prose or a check's explanation: "need not" turned into "does not", a claim about later developments, a qualification dropped. Each sentence of yours that asserts mathematics is either an atom's statement or is argued where it stands.
- **Checks.** Five to ten, where the mathematics calls for one, each with `about`, a capability from the seven, a `form`, an answer key and an explanation. The question has a determinate answer and the key accepts every correct one. Each has a Lean certificate: the keyed answer is right and each other option is wrong.
- **Atoms are not yours to edit.** Where an atom needs changing or is missing, open one issue, "Atom requests from <development id>", and work around the gap in prose. Requests are triaged before anything is written ([an example](../../docs/commissions/uniform-fibres-atoms-round-2.md)).
- **When an atom you show is edited**, the editor brings your development into line in the same pull request; `python3 tools/lint_atom_edits.py` lists the developments each changed atom is shown in.
- **Before the pull request:** render the page and answer each check right and wrong; run the validators in `AGENTS.md` and the Lean build of your files. The pull request puts judgement calls first, then the mathematics you added in prose, then each place the format was awkward. Your full report goes on the pull request; a note to a coordinating session carries the link.
