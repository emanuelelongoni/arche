# Developments

**Trial.** This directory holds the one development written for the gluing trial. The format is provisional and no schema validates it yet. Do not write more developments until the owner has ruled on [the trial's findings](../../docs/vision/gluing-trial.md).

A development is a sustained piece of exposition that cites atoms and carries its own prose ([glossary](../../GLOSSARY.md)). The source is Markdown with YAML front matter (`id`, `title`, `purpose`, `assumes`) and three line directives:

| Directive | Shows |
|---|---|
| `::atom <id>` | The atom's body, unedited |
| `::problem <id>` | A problem, with its solution atom folded away |
| `::check` … `::answer` … `::end` | A quick question written for this development |

To read one:

```sh
python3 tools/render_development.py library/developments/<id>.md
```

This writes `<id>.html` beside the source. The page loads its typesetting from a CDN, so it needs a network connection. The HTML is a build product and is not committed.
