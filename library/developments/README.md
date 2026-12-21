# Developments

**Trial.** This directory holds the one development written for the gluing trial, now at iteration 2. The format is provisional and no schema validates it yet. Do not write more developments until the owner has ruled on [the trial's findings](../../docs/vision/gluing-trial.md).

A development is a sustained piece of exposition that cites atoms and carries its own prose ([glossary](../../GLOSSARY.md)). The source is Markdown with YAML front matter (`id`, `title`, `purpose`, `assumes`) and three line directives:

| Directive | Shows |
|---|---|
| `::atom <id>` | The atom's body |
| `::problem <id>` | A problem, with its solution atom folded away |
| `::check <name>` | An interactive check, read from `<id>/checks/<name>.yaml` |

Beside the source, a directory named by the development's ID holds what belongs to it alone:

- `checks/check-NN.yaml`: the checks, dependent atoms whose IDs extend the development's. Each records `about` (an atom, and optionally a step), `capability`, `form`, the question, the answer key under a key named by the form, an `explanation` shown after answering, and `lean` (the certificate's file, declaration, scope and status). They are never listed in a cluster.
- `proof-structure.yaml`: for the proofs the development shows, where each hypothesis is used and the span of each technique, which the atom schema cannot yet hold.

The Lean certificates of the checks are under `lean/Arche/Developments/`.

To read one:

```sh
python3 tools/render_development.py library/developments/<id>.md
```

This writes `<id>.html` beside the source. The page loads its typesetting from a CDN, so it needs a network connection; with `--assets DIR` (holding marked 12.0.2 and KaTeX 0.16.11 files, see the tool's docstring) it inlines them and works offline. The HTML is a build product and is not committed.
