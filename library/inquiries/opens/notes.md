# Notes on "Finite looks"

Written by Opus 5.6, 2 January 2027.

## Sources

Opened on 1 and 2 January 2027, unless it says otherwise.

| Sentence | Source |
|---|---|
| A choice between separate things cannot be made within a fixed time; the railway crossing; written in 1984 | Lamport, [Buridan's Principle](https://lamport.azurewebsites.net/pubs/buridan.pdf), read. The head of the file says 31 October 1984, revised 24 February 2012, to appear in Foundations of Physics |
| The theorem of Rice and Shapiro | [Rice–Shapiro theorem](https://en.wikipedia.org/wiki/Rice–Shapiro_theorem). The original works were not opened. The proof in the text is complete, from the halting problem |
| Nobody has settled whether the third box answers for each number from 1 on | The Collatz problem. Several announcements of 2026, none accepted, as far as a search on 2 January 2027 shows. **This will date** |
| Sierpiński 1920, Sorgenfrey 1947, Alexandrov | From general knowledge. Fundamenta Mathematicae 1 (1920) and Bulletin of the AMS 53 (1947) were not opened |
| The Toronto problem | [Toronto space](https://en.wikipedia.org/wiki/Toronto_space); Brian, The Toronto problem (2013), only its review in zbMATH read, which says that an example of the smallest uncountable size needs the continuum hypothesis to fail. No solution found on 2 January 2027. **This will date** |

## Theorems

| Claim | Atom |
|---|---|
| The halting problem, Rice's theorem | `logic.diagonal.halting`, `logic.diagonal.rice` |
| Only one dust | `top.characterisations.rationals`, with another proof |
| The irrational numbers have a complete distance, the fractions have none | `top.metrisation.eg-irrationals` |
| Parts of the line with a complete distance | `top.metrisation.polish` |
| The instrument that rounds down | `top.characterisations.sorgenfrey`; the proof here is a direct one, by names |
| Continuous exactly at the irrational numbers, never exactly at the fractions | `ana.cont.continuous-at-irrationals` |
| Finitely many verdicts suffice | `top.compact.lebesgue-number` is near |

Everything else that the text claims is in mathematics.yaml.

## The proof about the dust

Each point other than the head of its province lies in exactly one smaller province, and the head is the point with the smallest number. So addresses are all finite words in the positive whole numbers. That a set is open can be read from addresses: this needs only that the province of a word without finitely many of its parts is open. No diameters are needed. In the piece the provinces are stretches and rectangles with irrational ends, and their order is fixed in `province` of math.js.

## Neighbours

The readings `dev.top.limits.continuity.open-sets-only` and `dev.top.base.construct.countable-lists` tell distances with the same open sets, the squeeze of the line and lists of open sets. "One for all" has the umbrellas; here they occur only as the task `referees`, with a proof of its own.

## Readings

An Opus 5.6 subagent that had not written the text read it once with doubt, and read the corrected passages again, on 2 January 2027. Its findings are worked in. No independent review has happened yet, and no claim in `mathematics.yaml` has a certificate.
