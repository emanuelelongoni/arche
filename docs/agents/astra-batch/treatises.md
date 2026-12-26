# Treatises: what waits for Astra

Written by Opus 5.6, 25 December 2026. Seven treatises, `library/treatises/<name>.md`, with `certificates/<name>.json` (for each mark: the theorems, what they say, what is missing) and Lean in `lean/Arche/Developments/Treatises/`. The first five are in `main`, but not online: the site is held. `planes` and `bells` are on PR 1661 and stay out of `main` until they are reviewed.

## 1. Review wanted, in this order

1. **`bells.md` (permutations, new).** One Opus 5.6 agent wrote the Lean and corrected two sentences. No sceptic has read the text. Look first at the proof under "Two, and never one", at "Rooms of one size" (from any row one finds the beginning of its lead), at the last section on singles, and at the history (Stedman 1677, Thompson 1886, Rankin 1948, Holt on 7 July 1751). The sources for Holt are secondary (Wikipedia; Morris, The History and Art of Change Ringing).
2. **`planes.md` (elimination and rank, new).** Doubted twice by Opus 5.6 agents. Four sentences were changed after the second time and not read again: the map and the block of the columns, why d is not 0, "in a square table", the sign of a volume.
3. **`loops`, `table`, `waves`, `primes`, `film`.** One doubting found one false sentence, one invalid inference and 23 missing steps. All were mended, and the mended sentences were never read again. So read the reasons, not only the statements: Lean certifies that a statement is true, not that the page proves it.
4. **Do the certificates say what the sentences say?** For all seven, the JSON against the sentence before each mark.
5. **`library/subjects/groups.md` (the subject Groups, new, PR 1661).** It tells a history and proves nothing, so nothing in it has a certificate. Nobody but its writer has read it. Look first at the quotations and years against their sources, at "What comes back" (from the table one finds the four subgroups of size 3, and the group moves them as the four things), at the sums of the matrices (3 once, 1 six times, 0 eight times, -1 nine times), and at the seven sentences under "Around it". The scene `web/scenes/groups.js` computes every picture from the group itself.
6. **`squares.md` (numbers, new, PR 1661).** Read by nobody but its writer; no Lean yet. The statement on primes and the symmetric name was checked by computer for every prime p < 3000 that leaves 1 on division by 4. Look first at the proof under "Thirteen" (parity of the number of digits, p' = n), at the second measure f under "No other way" (Dehn's theorem), and at "Shapes that come back" (signs, and that the inverse of the factor is whole).
7. **`lens.md` (the derivative, new, PR 1661).** Read by nobody but its writer; no Lean yet. Look first at the lemma on chords that contain the point (it carries Takagi's curve, the halving proof and the area), at the second lens (f' only has to exist near a, and to have a slope at a), at the bell, and at the sentences on the plane at z = 0 and at the fold.
8. **`game.md` (logic, new, PR 1661).** Read by nobody but its writer; no Lean yet. The rule for rows was tried by computer against every play (rows up to 11 points, 3 rounds; winning play up to 20 points, 4 rounds). Look first at the two proofs that join the game to the sentences (depth, endless worlds, finitely many statements), at the rule on gaps with endless gaps (0, 1, 2, ... with a line Z behind; the world of type N followed by the negatives), and at the step from wishes to the zero-one law.
9. **`roots.md` (fields, new, PR 1661).** Read by nobody but its writer; no Lean yet. Arnold's proof. Look first at the two paragraphs of care under "Five points" (detours around zeros of radicands; why one branch goes on being a solution), at the definition of depth against the lemma, at the exact depths 1, 2, 3 for the degrees 2, 3, 4 (upper bound by the formulas, lower bound by the dances), and at the cases u = 0 and w = 0.
10. **`horizon.md` (geometry, new, PR 1661).** Read by nobody but its writer; no Lean yet. Look first at the flat case of Desargues (which cases of position the proof passes over), at Pascal (the choice of the seventh point, division by K, the claim that l1 and l4 do not meet on the circle), at the reason why the curve with 0, 1, 2 points at infinity is an ellipse, parabola, hyperbola, and at the sentence that duality needs no new proof.
11. **`grids.md` (rings, new, PR 1661).** Read by nobody but its writer; no Lean yet. Look first at the proof under "Two shapes" (that the two half points cover the hole, and the exclusion of s/2), at the passage from two shapes to unique factorisation of ideals under "The shapes multiply", at the congruences modulo 20, and at the bound 163/4 under "Forty primes".
12. **`library/subjects/linear.md` (the subject Linear algebra, new, PR 1661).** One table of nine numbers, from the first problem in the eighth of the Nine Chapters, read in six ways. It has no certificate, and nobody but its writer has read it. Look first at the box with t for a (Cramer's rule by pushing), at the reason why the table satisfies its own equation, at "What comes back" (every table with three rows and the numbers 1, 2, 6 is the same map on other axes), at the seven neighbours, and at the quotations and years against the linked sources. The scene `web/scenes/linear.js` computes every picture from the table and the three numbers that the reader sets.

## 2. Certificates wanted

Each of these stands on a page as "On trust", or is a reason in a proof that no theorem covers.

| Page | Claim | Hint |
|---|---|---|
| loops | Space without two points: maps of the sphere are classified by two integers, so the puzzle with a square net has no solution | TauCeti has `sphereWedgeHomotopyGroupBasis` and Hurewicz. Missing: the homotopy equivalence with a wedge of two spheres. The module needs 610 files |
| loops | A covering with n storeys that is not connected also comes from two permutations | Proved for connected ones; take a disjoint union |
| loops | Every closed path is homotopic to one that can be read as a word | `faithful_list` covers wild paths another way; state it for itself |
| waves | The overshoot at a jump inside the string is the same share as at the end | `gibbs` in `Waves` does the end; localise |
| waves | The integral of z against z' is the area inside a curve without crossings | Green's theorem for such a curve; hard, may stay on trust |
| waves | The series of the plucked string adds up to the given formula | Sines and the periodic extension |
| primes | pi(x) < li(x) for every x from 2 to ten million | Certified only at ten million. A checked table with monotone bounds between |
| primes | pi(x) - li(x) changes sign infinitely often (Littlewood) | In no library here; may stay on trust |
| primes | L(chi) at 1 is the product over the primes in their order | TauCeti has it, about 1,160 files to compile |
| film | From an irrational direction to "comes near every point" (`line`) and from continuous pictures to regions (T1) | Check the reasons on the page |
| planes | The ranks of (A - z)^k for all z and k decide whether two complex matrices are similar | Jordan form; look in TauCeti |
| bells | The proof of {walk} by weaving, as its own theorem | `walk` uses it inside |
| bells | The last 42 rows of the peal are those of the small circle | Checked in Python only |
| squares | Euclid's algorithm ends at the gcd; ax + by = gcd; a prime divides a factor; unique factorisation | All in Mathlib |
| squares | [3;7,15,1] = 355/113, and the first digits of pi are 3, 7, 15, 1, 292 | Interval bounds for pi in Mathlib |
| squares | abs(alpha - p/q) <= 1/(x q^2) with x the exact remaining ratio | Mathlib has convergents of `GenContFract` |
| squares | For p = 1 mod 4 prime and n < p/2 with p dividing n^2+1: the quotients of (p, n) are a palindrome of even length, and the remainders in the middle satisfy x^2+y^2 = p | Our own statement; matrices [a,1;1,0] |
| squares | Dehn: a rectangle cut into finitely many squares has a rational ratio | A Q-linear map with f(1)=1, f(alpha)=-1; the grid of all cut lines |
| squares | A shape that comes back gives e with e^2-(a+d)e+(ad-bc)=0, ad-bc = 1 or -1, and e^k+e'^k is an integer | Short |
| squares | Lagrange: the name of a quadratic irrational repeats from some place on | On trust on the page |
| lens | Slope m at a: chords over intervals that contain a and shrink to it have slopes tending to m | `HasDerivAt`; straddle lemma |
| lens | Takagi's curve is continuous and has a derivative nowhere | Look in Mathlib first; the proof on the page is by dyadic chords |
| lens | On [u,v] some slope is at least, and some at most, the slope of the chord | Mean value theorem |
| lens | The area under a continuous f has the slope f; a function with slope 0 is constant; the area is G(v)-G(u) | In Mathlib |
| lens | (x+2/x)/2 - sqrt 2 = (x - sqrt 2)^2/(2x) | `field_simp` |
| lens | Second lens: f(a+h) = f(a)+f'(a)h+(c/2)h^2+o(h^2) if f' exists near a and has the slope c at a | Taylor-Young |
| lens | f(a+x/sqrt n)^n tends to exp(-c x^2/2) | From the row before, with log |
| lens | n! is asymptotic to sqrt(2 pi n)(n/e)^n | Stirling, in Mathlib |
| lens | M^k exp(-M^2/x^2) tends to 0, evenly for abs(x) at most a constant | `expNegInvGlue` nearby |
| game | If the page holds n rounds between two structures (finite relational language), they agree on sentences of quantifier depth at most n; and the converse | Ehrenfeucht and Fraisse; look in Mathlib's `ModelTheory` and in Foundation |
| game | Two finite linear orders with a and b points are alike for n rounds exactly if a = b or both are at least 2^n - 1; no sentence says "even" | Rule on gaps, walls at both ends |
| game | R and Q satisfy the same sentences about the order | Mathlib has the theory of dense orders without ends and its completeness |
| game | N and N followed by Z satisfy the same sentences about the order | The same rule, endless gaps |
| game | Zero-one law for graphs: the share of labelled graphs on N points tends to 0 or 1 | Bound (2N)^m (1-2^-m)^(N-m), then the game |
| roots | In S5 every 3-cycle is a commutator of two 3-cycles; the derived series of S4 is A4, V4, 1 | `decide`; Mathlib has `Equiv.Perm.not_solvable` |
| roots | No formula of any depth solves all equations of degree 5 | Hard as stated (monodromy); perhaps by the generic polynomial: its Galois group is S5, and Mathlib has `solvableByRad` |
| roots | Cardano's formula with u, v; the cubic for x1x2+x3x4; w1^2 = s1^2-4s2+4t; w1w2w3 = s1^3-4s1s2+8s3 | `ring` |
| roots | No root of x^5-x-1 is solvable by radicals over Q | Mathlib's archive has x^5-4x+2; on trust on the page |
| horizon | Four points in general position in the projective plane go to four such points by exactly one matrix, up to a factor | Mathlib: projective frames, if there; otherwise by a basis |
| horizon | The ratio AC·BD/(BC·AD) of four rays is kept by an invertible matrix | Determinants of pairs |
| horizon | Desargues in the projective plane over a field | Vectors: a-a' = b-b' = c-c' after scaling |
| horizon | Pascal for six different points of x^2+y^2=z^2 | Search Mathlib and TauCeti first; by determinants, or as on the page |
| horizon | Three points lie on a line exactly if the three dual lines have a common point | Same determinant |
| grids | Z[i]: division with remainder, every ideal principal, p = 1 mod 4 is a sum of two squares | In Mathlib (`GaussianInt`) |
| grids | Every ideal other than 0 of Z[sqrt -5] is (alpha) or (alpha/2)(2, 1+s) | The page's proof is short: a shortest element, then distances. Class number 2 |
| grids | (2,1+s)^2 = (2), (3,1+s)(3,1-s) = (3), (2,1+s)(3,1+s) = (1+s), (2,1+s)(3,1-s) = (1-s) | `Ideal.span` calculations |
| grids | p = x^2+5y^2 gives p = 1, 9 mod 20 and 2p = x^2+5y^2 gives p = 3, 7 mod 20 (p prime, not 2, 5); p divides some n^2+5 exactly for 1, 3, 7, 9 | Quadratic reciprocity in Mathlib |
| grids | x^2+x+41 is prime for x = 0, ..., 39; the ring of sqrt -163 has class number 1 | First by `decide`; the second perhaps in TauCeti; the list of nine stays on trust |

## 3. After that

Merge PR 1661, then the site can be moved forward. Certificates that Astra adds belong in `certificates/<name>.json` under the same marks.
