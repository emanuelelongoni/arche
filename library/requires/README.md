# What the texts above the readings rest on

Everything in Archē says what its reader must already have, so that a program can recommend it at the right moment and find a way to it. **No reader sees these lists on an inquiry, a treatise or any other text above the readings** (the owner, 27 December 2026).

| What | Where it is written | The rule |
|---|---|---|
| Entry (`library/atoms/`) | `requires` in the entry | [library/PREREQUISITES.md](../PREREQUISITES.md) |
| Reading | `needs` in the design of its inquiry, `{}` if it needs nothing | [the levels](../../docs/proposals/levels/README.md) |
| Inquiry in chapters, treatise, subject page, arc, atlas page, story | `<kind>/<id>.yaml` in this folder | this page |

`python3 tools/requires.py` fails if one of them is missing, if something named is not there, or if an entry leads back to itself. `tools/check.py` runs it, so **new content without its list does not pass**. It cannot see whether a list is right.

A file beside the text, and not in its head: a changed head would void the text's review and approval.

## The form

```yaml
# library/requires/treatise/halves.yaml
- reading: dev.top.surfaces.euler.count-triangles   # or   atom: grp.foundations.group
  from: One half each
  light: true
  reason: "The number V - E + F is taken from there."
- known: derivatives
  reason: "The slope of a curve is used once."
```

- `reading`, `atom` or `known`, exactly one. Prefer a written reading, if it teaches the matter to somebody new to it. Otherwise name the entry: the definition, if the notion is needed, the statement, if the result is. Never a refuted claim. `known` takes a word of [known.yaml](known.yaml), if the everyday meaning is enough.
- `from`: the exact heading of the chapter where it is first needed. Left out if it is needed from the start. A story has no chapters.
- `light: true`: only one place needs it, and a reader can pass over that place and lose nothing else.
- `reason`: one plain true sentence on what the reader does with it in this text.

## What counts

Imagine a reader who knows school mathematics (fractions, equations, polynomials, plane geometry, whole numbers and primes, sets and maps, induction and proof by contradiction, elementary counting) and has your list, and nothing else. They can follow the text, tasks and solutions included. Take one item off, and somewhere they get stuck. That is the whole test.

1. What the text itself explains is not needed. Long texts explain nearly everything, so most lists have between 0 and 8 items.
2. A theorem that is only quoted with its meaning, a piece of history, a look ahead and a link for further reading are not needed. What an argument or a task uses without explaining it is.
3. Only what comes directly before: normal subgroups, and not groups as well.
4. `[]` says that somebody looked and that the text needs nothing. A missing file says that nobody has looked. Never write `[]` because you found nothing.
5. What the library does not hold you do not replace by something similar. Say it in the pull request: it is an entry that ought to be written.

## Whoever certifies

A certificate shows what a proof really uses. If yours leans on a result that the written argument uses too and that `requires` does not name, add it to the entry. If the certificate takes another way, leave the list alone: it speaks of the text.
