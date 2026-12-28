# Notes on "In front of everyone"

Written by Opus 5.6, 27 December 2026. Eight chapters, because agreement by powers and the lock that snaps shut are two ideas.

## Sources

Opened on 27 December 2026, if nothing else is said.

| Sentence | Source |
|---|---|
| Naor and Shamir 1994, two sheets | [Visual cryptography](https://en.wikipedia.org/wiki/Visual_cryptography) |
| Miller 1882; Soviet pages used more than once | [One-time pad](https://en.wikipedia.org/wiki/One-time_pad) |
| Shannon 1949, as many keys as messages | [the paper](https://pages.cs.wisc.edu/~rist/642-spring-2014/shannon-secrecy.pdf) |
| Shamir 1979, not quite two pages; eleven scientists, 462 locks, 252 keys, from Liu's book | [the paper](https://web.mit.edu/6.857/OldStuff/Fall03/ref/Shamir-HowToShareASecret.pdf); the year 1968 of the book is from memory |
| Seven cards: Kirkman 1847, the Moscow Olympiad 2000, the sum modulo 7 | [arXiv 1301.4289](https://arxiv.org/abs/1301.4289), [arXiv 2009.13644](https://arxiv.org/abs/2009.13644) |
| Diffie and Hellman 1976, Williamson 1974, known in 1997 | [Diffie–Hellman key exchange](https://en.wikipedia.org/wiki/Diffie%E2%80%93Hellman_key_exchange) |
| 240 digits, December 2019, six people | [Discrete logarithm records](https://en.wikipedia.org/wiki/Discrete_logarithm_records), which says itself that it may need an update. *This sentence will date.* |
| 270 digits, September 2026 | [RSA Factoring Challenge](https://en.wikipedia.org/wiki/RSA_Factoring_Challenge). *This sentence will date.* |
| Rabin about 1978 | [Rabin cryptosystem](https://en.wikipedia.org/wiki/Rabin_cryptosystem) |
| Goldwasser, Micali and Rackoff 1985 | [Zero-knowledge proof](https://en.wikipedia.org/wiki/Zero-knowledge_proof) |
| Shor 1994 | [Shor's algorithm](https://en.wikipedia.org/wiki/Shor%27s_algorithm) |
| August 2024, three standards, two of them with small errors | [Post-quantum cryptography](https://en.wikipedia.org/wiki/Post-quantum_cryptography) |
| Chaum's dinner, 1988 | search extracts and Wikipedia |
| Rivest, Shamir and Adleman 1978; the prize of a million dollars | from memory, not opened |
| Den Boer's five cards, 1989 | search extracts only |
| Shares for every rule: exponential, and a lower bound of about $n / \log n$ | search extracts of Beimel and Farràs (2020) and of Beimel (2023); the papers could not be opened |

## Theorems

Atoms on the branch `claude/inquiry-uniform-fibres`. For those with a star the statement was laid beside the text; the others were found by name only. Whether each has a certificate was not looked up.

| Here | Atom | Difference |
|---|---|---|
| As many keys as messages; The mask | `prob.codes.secrecy`* (a), (b) | here the group is the remainders on division by $n$ |
| The secret at zero | `nt.computation.secret`* | here a prime field, and the places $1, 2, \dots$ |
| shares that are added | `x.nt.computation.secret-sums` | |
| at most $2\log_2 a$ multiplications | `nt.computation.power`* (a) | none |
| What is proved (powers) | `grp.foundations.diffie-hellman-keys-agree`* | |
| two lists | `nt.computation.giant-steps`* | here one example |
| The way back | `nt.computation.rsa`* (a) | none |
| four roots, the machine | `nt.computation.four-roots`* | here the machine answers for all squares, and a common divisor ends the search |
| the coins on the net | `logic.interactive.three-colouring`*, `logic.interactive.zero-knowledge` | here coins on a table |
| Why rename the colours | `logic.interactive.false-same-colours`* | |

No atom was looked for: how short a share can be, seven cards, the common number that the listener can find ("Nothing from nothing"), knowing an exponent, the machine that finds periods, the dinner, the locks, the five cards, the liar. Astra should look at these first.

## On trust

Still without a proof in the text or in the library:

1. Shor's theorem. The entries `ana.quantum.period-finding` and `ana.quantum.factor-from-order` stand only in pull request 1179.
2. What is known on shares for every rule.

## Checked, and not

`check.mjs` tests by numbers: both kinds of sheets, the masks, the shares for two and for three with every group of people, the seven cards for all drawings that Anna can make, the sum modulo 7, that random conversations always leave rectangles, the powers and lists modulo 29, all messages modulo 33, the four roots modulo 91 and the machine for every start, the net and its faulty colouring, true and invented rounds with an exponent, the dinner in all cases, 462 and 252, the five cards in all cases and cuts, and the liar against all 1331 parabolas.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. All eight pieces were used by a script at both sizes, and looked at after use. Nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
