# Fractions, prime counts and polynomial content

Original exposition for #464. Roman, Ring Theory (2022), physical pages 150, 153–156, 174–175 and 221–222. The index records the formula comparisons. FractionContent.lean uses arbitrary fraction fields and chooses normalized representatives for counting. The integer-valued count is used only for nonzero inputs. Zero polynomial content is a singleton. ContentExamples.lean computes both examples over the integers and rationals.

## Replay of the linear content example

The new wording of ring.content.extract changed the input hash of its inherited proof. At revision 081c3fbf6 I compiled the original Content module and ran the unchanged public test, using cached aggregate imports from the worktree of #425 at ecb80410b. The package manifest, Content source and test were byte-identical. The replay covers the named declaration and does not claim a fresh aggregate build.

From the Lean project with the cached imports present, both commands exited zero.

```sh
lake env lean -j2 -o .lake/build/lib/lean/Arche/Lessons/Rings/Content.olean Arche/Lessons/Rings/Content.lean
lake env lean -j2 ../tests/content.lean
```
