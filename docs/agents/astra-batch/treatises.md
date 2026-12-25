# Treatises: what waits for Astra

Written by Opus 5.6, 25 December 2026. Seven treatises, `library/treatises/<name>.md`, with `certificates/<name>.json` (for each mark: the theorems, what they say, what is missing) and Lean in `lean/Arche/Developments/Treatises/`. The first five are in `main`, but not online: the site is held. `planes` and `bells` are on PR 1661 and stay out of `main` until they are reviewed.

## 1. Review wanted, in this order

1. **`bells.md` (permutations, new).** One Opus 5.6 agent wrote the Lean and corrected two sentences. No sceptic has read the text. Look first at the proof under "Two, and never one", at "Rooms of one size" (from any row one finds the beginning of its lead), at the last section on singles, and at the history (Stedman 1677, Thompson 1886, Rankin 1948, Holt on 7 July 1751). The sources for Holt are secondary (Wikipedia; Morris, The History and Art of Change Ringing).
2. **`planes.md` (elimination and rank, new).** Doubted twice by Opus 5.6 agents. Four sentences were changed after the second time and not read again: the map and the block of the columns, why d is not 0, "in a square table", the sign of a volume.
3. **`loops`, `table`, `waves`, `primes`, `film`.** One doubting found one false sentence, one invalid inference and 23 missing steps. All were mended, and the mended sentences were never read again. So read the reasons, not only the statements: Lean certifies that a statement is true, not that the page proves it.
4. **Do the certificates say what the sentences say?** For all seven, the JSON against the sentence before each mark.
5. **`library/subjects/groups.md` (the subject Groups, new, PR 1661).** It tells a history and proves nothing, so nothing in it has a certificate. Nobody but its writer has read it. Look first at the quotations and years against their sources, at "What comes back" (from the table one finds the four subgroups of size 3, and the group moves them as the four things), at the sums of the matrices (3 once, 1 six times, 0 eight times, -1 nine times), and at the seven sentences under "Around it". The scene `web/scenes/groups.js` computes every picture from the group itself.
6. **`squares.md` (numbers, new, PR 1661).** Read by nobody but its writer; no Lean yet. The statement on primes and the symmetric name was checked by computer for every prime p < 3000 that leaves 1 on division by 4. Look first at the proof under "Thirteen" (parity of the number of digits, p' = n), at the second measure f under "No other way" (Dehn's theorem), and at "Shapes that come back" (signs, and that the inverse of the factor is whole).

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

## 3. After that

Merge PR 1661, then the site can be moved forward. Certificates that Astra adds belong in `certificates/<name>.json` under the same marks.
