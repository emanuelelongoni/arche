# Four theorems on numbers

December 2026. Stories, readings and inquiries tell four theorems on numbers that the library did not prove. This note lists them, what was already there, and what was written. Written by Opus 5.6. The new atoms are drafts, without a Lean certificate and without an independent review.

## The four theorems

| Theorem | Atoms | What the proof uses |
|---|---|---|
| Among the polynomials of degree at most 2 only Cantor's two number all pairs (Fueter and Pólya, 1923) | `nt.remainders.pairing` | Remainders modulo one prime, and the area of a triangle. Lindemann's theorem is not needed. |
| 3x³ + 4y³ + 5z³ = 0 has only the solution 0 in fractions (Selmer, 1951) | `nt.places.selmer-global`, with `nt.units.cube-root-six` | Ideals and units in the field of the cube root of 6 |
| Two is a cube modulo p = 1 (mod 3) exactly if p = u² + 27v² (Gauss) | `nt.finite-equations.two-is-a-cube` | Gauss's count of the solutions of x³ + y³ = 1, `nt.finite-equations.cubic` |
| No list of remainders gives the primes that divide some x³ - 2 | `nt.dedekind-zeta.no-list`, with the general `nt.dedekind-zeta.lists` | The theorem of Bauer, `nt.dedekind-zeta.split`, and that of Kronecker and Weber |
| No fraction p/q is as near to e as 1/(4q³) | `nt.continued-fractions.e-distance` | The continued fraction of e |

## Beside them

- `x.nt.remainders.wedge`: polynomials that number the points of a wedge.
- `x.nt.remainders.whole-plane`: no polynomial of degree 2 numbers all pairs of integers.
- `x.nt.dedekind-zeta.which-lists`: three polynomials, two with a list of remainders and one without.
- `nt.places.false-cubic`: the local-global principle claimed for cubic equations, refuted by Selmer's equation.
- `x.nt.places.three-cubics`: a remainder, a guess and a theorem.
- `nt.elliptic.eg-cube-minus-two`: y² = x³ - 2 has two solutions in integers and infinitely many in fractions.

## Not done

- The bound for the least nonsquare that assumes the general Riemann hypothesis (Ankeny). It is a conditional theorem and needs much that the library lacks.
- Polynomials of degree 3 and 4 (Lew and Rosenberg, 1978). They are told as history, with the source.

## Sources

- M. B. Nathanson, *Cantor polynomials and the Fueter-Pólya theorem*, arXiv:1512.08261, presents the proof of M. A. Vsemirnov. The comparison of two points in Step 2 is from there. The count of the shares modulo a prime and the end of the proof are written for this library.
- Keith Conrad, *Selmer's example*, for the route through the field of the cube root of 6.

## Checks by computer

Small searches, not proofs: all quadratic polynomials with small coefficients that are injective on an 8 by 8 square and take the values 0 to 11 (only Cantor's two remain); the rule for 2 as a cube for all primes below 5000; the lists of remainders modulo 9 and 8 for all primes below 1500; the distance from e for all denominators below 20000; the norms and products in the field of the cube root of 6.
