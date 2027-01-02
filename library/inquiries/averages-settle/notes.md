# Notes on "The longer wait"

Written by Opus 5.6, 27 December 2026. Design: `averages-settle`.

## Sources

Looked up on 27 December 2026.

| Sentence | Source | Read |
|---|---|---|
| Two new record highs for each record low in the United States; records decay like $\frac1n$ in a climate that does not change | [Meehl and others, 2009](https://doi.org/10.1029/2009GL040736) | abstract (Crossref) |
| Weierstrass 1885; the proof with the coin is by Bernstein | [Bernstein, MacTutor](https://mathshistory.st-andrews.ac.uk/Biographies/Bernstein_Sergi/), [Bernstein polynomial](https://en.wikipedia.org/wiki/Bernstein_polynomial) | page. The biography gives 1911 for the proof, others 1912, so the text gives no year |
| Bézier curves are made of these polynomials | [Bernstein polynomial](https://en.wikipedia.org/wiki/Bernstein_polynomial) | page |
| Etemadi 1981 | [An elementary proof of the strong law of large numbers](https://doi.org/10.1007/BF01013465) | the record of the paper only. The proof in the text was written out from memory of the method and checked step by step |
| Kolmogorov 1930 | [Law of large numbers](https://en.wikipedia.org/wiki/Law_of_large_numbers) | page |
| Borel 1909, normal numbers; Borel 1950 on $\sqrt2$; nothing known about the sevens of $\pi$ | [Normal number](https://en.wikipedia.org/wiki/Normal_number) | page |
| Champernowne 1933 | [Champernowne constant](https://en.wikipedia.org/wiki/Champernowne_constant) | page |
| $\sqrt2$ is open; the proposed way for base $2$ and its condition | [Stephan, October 2026](https://arxiv.org/abs/2610.21899), [Normal Number, MathWorld](https://mathworld.wolfram.com/NormalNumber.html) | abstract; page. There is a claimed proof for base $2$ of 2018 ([1807.07338](https://arxiv.org/abs/1807.07338)). The page of 2026 still calls the question open, so the text says "as far as we know" |
| The quotients of $\sqrt[3]2$ are open | [1108.0087](https://arxiv.org/abs/1108.0087); a search on arXiv up to December 2026 found no proof | abstract |
| A proof announced in 2023 and withdrawn after two days | [Haynes](https://arxiv.org/abs/2310.12703) | page of the preprint, with the author's comment. It concerned cubic numbers whose conjugates are all real, so not $\sqrt[3]2$; the text says "for many such roots" and names nobody |

## Theorems

The statements of the atoms on the branch `claude/inquiry-uniform-fibres` marked with a star were read again for this comparison. The others are named by the design. No Lean certificate was opened.

| In the text | Atom | Comparison |
|---|---|---|
| The number of a friend | no atom | |
| The promise of a width | `prob.finite.markov-chebyshev`* | the case of a coin; the text uses independence in pairs only |
| Ten heads | `prob.averages.lead`*, `x.prob.averages.after-ten-heads` | the mean only |
| Seven coins from three tosses | `prob.averages.many-from-one`, `x.prob.averages.few-coins` | not read again |
| Polynomials imitate everything | `ana.integral.weierstrass`* | the same on $[0,1]$, with the proof by coins |
| Polynomials that only rise | no atom | |
| Records are independent | no atom | |
| Again and again, or not | `ana.measure.borel-cantelli`* | the same |
| Bounded results settle | `prob.averages.bounded`* | the same |
| Probably small, never settled ($\pm2^k$) | `prob.averages.false-weak-enough` | the same example |
| The averages of the friends go to infinity | no atom | |
| No rest without a mean | `prob.averages.no-mean`* | the text proves "no limit", the atom says "unbounded" |
| The average of pointers is a pointer | no atom | proof with $\frac{1+iX}{1-iX}$; one step on trust |
| Medians of the pointer | no atom | |
| The average of $n$ friends is typically $\ln n$, and does not stay near it | no atom | |
| When averages settle, first half | `prob.martingales.strong-law`* | the same; proof by cutting off, after Etemadi |
| Almost every number is normal | `prob.limits.normal-numbers`* | the same |
| The next quotient, between $\frac1k$ and $\frac2k$; averages of quotients without a bound | no atom | |
| Stick, bulbs, new values, longest run | no atom | |

Quoted without proof as well: that Champernowne's number has the right shares, and what stands under "Still open".

Left to others on purpose: the number of prime factors (`primes-first` has Turán's proof), walks of the lead (`walks`), averages without chance and first digits (the arc "On average").

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `top.compact.stone-weierstrass`.

That the means of all powers determine the spread on the circle is now derived from `top.compact.stone-weierstrass`.

## Checked, and not

`check.mjs` tests on the code of the pieces: the chances $\frac1n$ and the independence of records over all orders of up to six years, the simulated waits, lamps and pointers against their chances, the bound for the coin against the exact chances, the coins made from up to five tosses, the polynomials for $x$ and $x^2$, that the polynomial of the stairs only rises, the funnel between the gates, the spread of the average of three pointers, the two bars of the cut against sums, the inequalities in the proof of the law, the formula for $x$ and the chance of the next quotient for 300 beginnings, and the quotients named in the text. Simulations agree within the usual errors and prove nothing.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded. Every piece was used by the shared script and by one of my own, and no height changed. Safari, Firefox and a real phone were not tried. No proof has been compared with a certificate, and nobody has reviewed the mathematics independently.
