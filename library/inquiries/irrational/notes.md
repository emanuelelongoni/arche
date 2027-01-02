# Notes on "Nothing between 0 and 1"

Written by Opus 5.6, 27 December 2026. Design `irrational`.

## Sources

Opened on 27 December 2026. The original papers were not opened.

| Sentence | Source |
|---|---|
| An inch is exactly 2.54 cm | [International yard and pound](https://en.wikipedia.org/wiki/International_yard_and_pound) |
| Shechtman, 8 April 1982, aluminium and manganese, the disbelief, the new definition of a crystal | [NIST](https://www.nist.gov/node/1109896) |
| Liouville 1840 on $e^2$ | [Proof that e is irrational](https://en.wikipedia.org/wiki/Proof_that_e_is_irrational) |
| Liouville 1844 | [MacTutor, Liouville](https://mathshistory.st-andrews.ac.uk/Biographies/Liouville/) |
| Lambert in the 1760s, Hermite's way, Niven 1947 | [Proof that π is irrational](https://en.wikipedia.org/wiki/Proof_that_pi_is_irrational) |
| Hermite 1873, Lindemann 1882 | [MacTutor, Hermite](https://mathshistory.st-andrews.ac.uk/Biographies/Hermite/) |
| Erdős 1962 | [Cambridge](https://www.cambridge.org/core/product/C58E2A11581CC8339EB40B2176DADBC5/core-reader) |
| Apéry, June 1978, the disbelief, Beukers, the factor $(\sqrt2-1)^{4n}$ | [Apéry's theorem](https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_theorem) |
| Euler's constant: nothing known, the denominator would be enormous | [arXiv 2511.01849](https://arxiv.org/abs/2511.01849), [MathWorld](https://mathworld.wolfram.com/Euler-MascheroniConstant.html) |
| $\zeta(5)$, September 2026; infinitely many odd ones irrational | [arXiv 2611.16156](https://arxiv.org/abs/2611.16156), [formal check](https://github.com/danromik/zeta5-irrationality) |
| Schanuel's conjecture, announced December 2026 | [MathWorld](https://mathworld.wolfram.com/SchanuelsConjecture.html), [DataCamp](https://www.datacamp.com/blog/OpenAI-claimed-proof-schanuels-conjecture) |
| All odd powers, December 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf) (abstract), [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/382.md), read on 28 December 2026. **This will date** |

**These will date:** the paragraphs on $\zeta(5)$, $\zeta(7)$ and Schanuel's conjecture. Read them again before the text goes online.

Without a source: the well-known names (Dirichlet's theorem, Legendre's polynomials, Euler's value $\frac{\pi^2}6$), and "everybody expects" about Euler's constant.

## Theorems and atoms

Read beside the atom's statement on `claude/inquiry-uniform-fibres`, not beside its certificate.

| Here | Atom | Difference |
|---|---|---|
| The test of the rulers | `nt.irrational.test` | none; the converse is the task with boxes |
| Small gaps for every irrational number | `nt.approx.dirichlet` | there $\frac1{N+1}$, here less than $\frac1N$ |
| Roots of an equation that begins with 1 | `nt.approx.rational-root` | there also: the root divides $c_0$ |
| $a e^2 + b e + c = 0$ only for zeros | `nt.transc.e`, `nt.approx.e-squared` | special case of the first, contains the second |
| $e^r$ and $\ln r$ | `nt.irrational.exponential` | none |
| $\pi^2$ | `nt.irrational.pi-squared` | none |
| Liouville's theorem | `nt.approx.liouville` | there $f$ has no rational root; here $\alpha$ is irrational and $f$ may have some |
| The number $L$ | `nt.approx.liouville-number` | none |
| $\sqrt2$ as a sum of two transcendental numbers | `nt.irrational.two-liouville` | there every real number is a sum of two Liouville numbers; here only an example, $\sqrt2$, with transcendental ones |
| Hermite's theorem | `nt.transc.e` | none |
| Lindemann's theorem | `nt.transc.lindemann-weierstrass`, `nt.transc.values` | quoted, not proved here |
| Least common multiple, from below | `nt.elementary-primes.chebyshev` (b), `nt.elementary-primes.eg-lcm` | for odd numbers the same bound; the atom also treats even ones |
| Least common multiple, from above | `nt.irrational.lcm-upper` | there $3.1^n$ for large $n$; here only $4^n n^{\sqrt n}$, for all $n$ |
| $\ln 2$ by Legendre's polynomials | `nt.irrational.log-two` | same bound $(3-2\sqrt2)^n$ |
| $\zeta(3)$ | `nt.approx.zeta-three`, `nt.approx.zeta-three-integrals`, `nt.irrational.beukers-bound` | quoted, not proved here |
| $e+\pi$ or $e\pi$ | `x.nt.transc.e-plus-pi` | there one of the two is transcendental; here one is irrational |
| The only fast fraction | `nt.irrational.unit-fractions` | there an equivalence, here only the harder direction |
| The matrix $C$ | `lin.charpoly.companion` | the same matrix; the atom has any field, and also the minimal polynomial |

No atom found by a search by name: polygons in lattices of any dimension (`grp.linear.crystallographic-restriction` is related), the simple angles with simple cosines, the tetrahedra round an edge, primes from $\pi^2$, the table that dies out.

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `nt.units.half-square`, `nt.approx.convergents`, `nt.continued-fractions.e`, `nt.transc.lindemann-weierstrass`, `nt.approx.zeta-three-integrals`, `nt.analytic.prime-number-theorem`, `nt.elementary-primes.equivalents`.

New in the text on 28 December 2026: $|e-\frac pq|>\frac1{4q^3}$, from `nt.continued-fractions.e`, `nt.approx.convergents` and `nt.units.half-square`. Since 2 January 2027 it is an entry with a certificate too, `nt.continued-fractions.e-distance` (a), and linked. For $\zeta(3)$ the text gives the bound $27^{-n}$ of the entry.

Quoted besides: Erdős's theorem and Euler's sum.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script at both sizes. The writer read the text once more from the first line to the last. Nobody has reviewed the mathematics independently, and no Lean certificate was written for it. Safari, Firefox and a real phone were not tried.
