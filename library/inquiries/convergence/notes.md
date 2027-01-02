# Notes on "Sooner or later"

Written by Opus 5.6, 2 January 2027.

## Sources

Opened on 2 January 2027, unless it says otherwise.

| Sentence | Source |
|---|---|
| Shared texts and calendars are built on joining that is commutative, associative and idempotent; a set from which one removes by a second list | [Conflict-free replicated data type](https://en.wikipedia.org/wiki/Conflict-free_replicated_data_type) |
| Flehinger, 1966: however often one averages, the ends approach each other, with log 2 between them | [On the Probability that a Random Integer has Initial Digit A](https://doi.org/10.1080/00029890.1966.11970894), American Mathematical Monthly 73. Only the record was opened, not the paper. That the repeated averages never settle and that their ends approach each other is from general knowledge and no argument rests on it |
| Worlds of sets without the axiom of choice in which there is no ultrafilter without finite sets; the number of regions needed near the light is not decided by the axioms | General knowledge (Feferman and Blass; the dominating number). No argument rests on it |
| Ramsey 1930; Ellis' lemma; Graham and Rothschild's guess; Hindman 1974; Baumgartner 1974; Galvin and Glazer | The introductions of arXiv 2607.17333 and 2607.17666 name them, except Ramsey and Ellis, which are general knowledge |
| No single sequence with all sums and products in one colour | Hindman, [Partitions and sums and products of integers](https://doi.org/10.1090/S0002-9947-1979-0517693-4), 1979. Only the record was opened |
| Owings' question for two colours, a yes announced in July 2026; three colours can fail | Huang, Lian, Shao, Xiao, Xu, Zhang, [arXiv 2607.17333](https://arxiv.org/abs/2607.17333), introduction and section 5 read. A preprint. **This will date** |
| Blass, Hirst and Simpson 1987, both bounds; the upper one is not the best possible | Liu and Patey, [arXiv 2607.17666](https://arxiv.org/abs/2607.17666), introduction read. A preprint. **This will date** |

## Theorems

| Claim | Atom |
|---|---|
| Ultrafilters exist above families with common points | `top.compact.ultrafilter` |
| A limit along an ultrafilter | `x.top.filters.ultralimit` is an exercise with the same content |
| Ramsey's theorem for infinite sets | `comb.ramsey.infinite`; the proof in the text is another one |
| Hindman's theorem | `comb.ramsey.hindman`; the proof in the text is told through votes |
| Zorn's lemma | `grp.order.zorn` |

Everything else that the text claims is in mathematics.yaml.

## Conventions

A voting rule is an ultrafilter that contains no finite set, on the positive whole numbers. In $p + q$ one draws first according to $p$: $A$ is strong if for $p$-most $m$, for $q$-most $n$, $m + n$ lies in $A$. So $p \mapsto p + q$ is continuous. Books differ.

The field is the space of Arens and Fort. Steps of a walker may repeat.

## Neighbours

The readings on nets and filters tell lamps for every real number, stages as open sets, and unordered sums; they are linked and not told again. `ramsey` only mentions Hindman's theorem. `varieties` derives the vote of an ultrafilter in products. The random drawing of `baire` is not used.

## Readings

An Opus 5.6 subagent that had not written the text read it once with doubt, and read the corrected passages again, on 2 January 2027. Its findings are worked in. No independent review has happened yet, and no claim in `mathematics.yaml` has a certificate.
