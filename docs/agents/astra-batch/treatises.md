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
12. **`library/subjects/linear.md` (the subject Linear algebra, new, PR 1661).** One table of nine numbers, from the first problem in the eighth of the Nine Chapters, read in six ways. Reviewed and settled on 26 December 2026; certified. Look first at the box with t for a (Cramer's rule by pushing), at the reason why the table satisfies its own equation, at "What comes back" (every table with three rows and the numbers 1, 2, 6 is the same map on other axes), at the seven neighbours, and at the quotations and years against the linked sources. The scene `web/scenes/linear.js` computes every picture from the table and the three numbers that the reader sets.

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

## 4. Certificates for six pages (26 December 2026): written and entered

GPT-6.3 Astra wrote all 52. They are in `lean/Arche/Lessons/Astra/TreatisesHalvesZero/` and `LevelsAboveTreatises/`, and what each says and leaves out is in the `certificates/` folder beside each text. What follows is the request as it stood.

The owner wants PR 1661 to wait for these. The texts are reviewed and settled. Prose of history, and what the page marks as on trust, needs no certificate, except where a row asks for it. State each claim as the page does, by the route of its proof where it gives one. Names are proposals. Piece A: `halves` and `zero`. Piece B: `best`, `lists`, `groups`, `linear`.

### Piece A

| Name | Page | Claim | Hint |
|---|---|---|---|
| halves-share | `treatises/halves.md`, "One half each" | On a finite closed triangulated surface 3F = 2E, V - E + F = V - F/2, and if each triangle shares 1/2 among its corners in any way, the sum of 1 less what was taken is V - F/2 | Define the surface as a finite set of 3-element sets with the page's conditions (two triangles at each edge, one closed round at each corner). Use this one definition in all rows |
| halves-steps | same | A new corner in a triangle, a new corner on an edge, and the other diagonal in a quadrilateral (if it is no edge yet) leave V - E + F as it is and give such a surface again | |
| halves-height | "By height" | For different heights, a corner with 2j changes round it keeps 1 - j; so peaks - passes + hollows = chi, with j - 1 passes counted at 2j changes. The number of changes is even. If chi = 0 there are at least two passes | |
| halves-angle | "By angle" | With flat triangles the sum of 360 degrees less the angles at a corner is 360 degrees times chi | Angles of a Euclidean triangle, in Mathlib |
| halves-girard | "By angle" | A spherical triangle within less than half of the sphere has the area alpha + beta + gamma - pi; if such triangles cover the sphere without overlap, V - F/2 = 2 | Hard. Look for lunes and areas in Mathlib and TauCeti; if the area is out of reach, take the area of a lune as a hypothesis and say so |
| halves-six | "In equal parts" | The sum of 6 - n_v is 6 chi. If chi = 2 and all n are 5 or 6, exactly twelve are 5. If all n are equal and at least 3, n is 3, 4 or 5 and V is 4, 6 or 12 | |
| halves-wind | "The wind" | For any set of disjoint pairs (corner, edge at it) and (edge, triangle at it), calm corners - calm edges + calm triangles = chi | |
| halves-handle | "Handles" | Taking out two triangles and gluing the borders changes V - F/2 by -2; so chi = 2 - 2g after g handles on a ball | The count is enough; the gluing itself may stay out of scope |
| halves-loops | "What stands behind the number" | On a connected closed triangulated surface: with a spanning tree of the corners and one of the triangles across the other edges, 2 - chi edges are left; modulo 2 their closed ways are independent modulo borders and generate all rounds modulo borders | Linear algebra over the field of two elements, or the page's own peeling |
| zero-ideal | `treatises/zero.md`, "Declared nothing" | Every ideal of the integers is generated by its smallest positive element, and so for polynomials over a field; modulo x^2+1 the products are those of the complex numbers; f(a+x) = f(a) + f'(a)x modulo x^2; modulo x-a, f is f(a) | In Mathlib |
| zero-field | "When nothing has no parts" | For p prime the integers modulo p are a field; for f irreducible over F, so is F[x]/(f); a polynomial of degree d over a field has at most d zeros; x^2-1 has the zeros 1, 3, 5, 7 modulo 8 | |
| zero-both | "Two at once" | If ru + sv = 1 in a commutative ring, R/(uv) is R/(u) times R/(v), with the page's formula; 15b - 14a; interpolation: k values at k different places determine one polynomial of degree below k | |
| zero-squares | "In either order" | For an odd prime p: -1 is a square modulo p exactly if p leaves 1 on division by 4, by the groups a, -a, 1/a, -1/a; then p is a sum of two squares, by the pigeonhole of the page; otherwise it is not; a+bi modulo p makes nothing with some number other than zero exactly if a^2+b^2 = 0 | |
| zero-byte | "Every byte a number" | x^8+x^4+x^3+x^2+1 is irreducible over the field of two elements, and the powers x^0 to x^254 are all different modulo it | `decide` on a small model. The page takes the powers on trust; with this row it need not |
| zero-far | "Nine signs and seventeen more" | In a field with an element alpha whose powers up to 25 are different: two different polynomials of degree at most 25 that are zero at 1, alpha, ..., alpha^16 differ in at least 18 coefficients; any nine places determine a word; so at most one word is within 8 of what is seen, and none if exactly 9 are wrong | The page's proof with P |
| zero-singleton | same, on trust there | If q^9 words of 26 signs over q >= 2 signs are given, two of them differ in at most 18 | Pigeonhole on eight signs |
| zero-find | "Where it was spoilt" | With n errors, 1 <= n <= 8, the equations for L have no solution for m < n, and for m = n exactly the product of the x - beta_j; the formula for e_j | |
| zero-map | "What nothing is" | The image of a ring map is R/N for its kernel N, and maps out of R/N are the maps out of R that send N to zero; Hilbert's basis theorem for polynomials over a field | In Mathlib |
| zero-circle | same, on trust there | Two real polynomials in x and y have the same values on the circle exactly if x^2+y^2-1 divides their difference | Remainder a(x) + b(x)y |

### Piece B

| Name | Page | Claim | Hint |
|---|---|---|---|
| best-konig | `arcs/best.md`, "Dominoes" | In a finite graph with two colours the largest matching has as many edges as the smallest cover has points. By the page's walk: either one more, or a cover of the same size | |
| best-threads | "Threads" | In a connected finite graph with positive lengths the shortest way from A to B is the greatest h(B) - h(A) over all h that differ by at most the length along each edge, and distances from A are such an h | |
| best-flow | "Water" | Greatest flow = smallest border, undirected, whole widths, by the page's augmenting argument, with a whole flow that is greatest; the version with directions | |
| best-line | "One line" | For a flow of strength F from A to B and any heights, the sum of flow times drop is F (h(A) - h(B)) | |
| best-current | "Current" | 1/Q <= P; equality at the harmonic voltages; they exist and are the only ones (connected net, positive conductances); the weighted mean is the best value at a knot, and a loop has a best current | |
| best-wall | "A wall" | A non-empty closed convex set in a Euclidean space has exactly one nearest point q to p outside, and it lies behind the hyperplane through q at right angles to the rope; the greatest distance of a separating hyperplane is this distance; two disjoint non-empty closed convex sets, one bounded, are strictly separated | |
| best-players | "Two players" | The minimax theorem for a finite matrix, by the page's separation; the best mixtures exist | |
| best-halves | "Where they do not meet" | Triangle: matching 1, cover 2, fractional 3/2 on both sides; the inequality between fractional matchings and covers; at least o - s points stay bare | |
| best-trust | same, on trust there | Duality of linear programming; the formula of Tutte and Berge | Mathlib has Tutte's theorem. If too long, they stay on trust |
| lists-never | `atlas/lists.md`, "A scale" | The weighted sum never changes on the named balanced nets, and from -1 at one knot and 0 elsewhere the game never ends; the same for every net that contains one of them | |
| lists-left | "What is left" | A finite connected simple graph that contains none of the balanced nets is a chain, 2,2,r, 2,3,3, 2,3,4 or 2,3,5; the list is where 1/p+1/q+1/r > 1 | |
| lists-ends | "Along a curve" | Q(x) + sum a_v x_v = 0 during the game; if Q is positive, the game with whole numbers ends; the squares for an arm; Q is positive exactly on the list | |
| lists-moves | "How long" | On the list: roots are of one sign; each knot exchanges them; each move lowers the number of positive roots with a value below zero by 1, so every game has the same number of moves, also for real numbers; 36, 63, 120 for the last three; n(n+1)/2 for chains and n(n-1) for forks 2,2,r | The counts for E by enumeration that Lean checks, without `native_decide` |
| lists-poles | "The solids" | A finite group of N > 1 rotations of the sphere turns about one axis, or 1/p+1/q+1/r = 1+2/N for the three orbits of poles; the solutions 2,2,r and 2,3,3 and 2,3,4 and 2,3,5 with N = 2r, 12, 24, 60 | |
| lists-balanced | "Matrices" | A connected net with a balanced system of weights is one of the first section or two knots with two threads | |
| lists-mckay | "Matrices" | For a finite group G of 2 by 2 unitary matrices of determinant 1 that contains -1: 2 d_i is the sum of the d_j beside i, no thread goes from a knot to itself, multiplicities are symmetric | Characters in Mathlib and TauCeti. If only a part can be done, the weights and the sums of their squares 24, 48, 120 |
| lists-pictures | "Maps" | At least (s-1) s^(-Q(d)) classes over a field with s elements; 15 classes for 2;1,1,1 and s+49 for 2;1,1,1,1, all arrows to the middle; three different lines through zero in a plane go to y=0, x=0, y=x; four numbered ones have exactly one parameter other than 0 and 1 | |
| lists-balls | "Two hundred and forty" | With 2Q as squared length for E8, points other than zero are at least sqrt 2 from zero, and exactly 240 are at that distance; at most six unit circles touch one | |
| lists-area | "One knot too many" | qr+pr+pq-pqr is 3, 2, 1, 0, -1 for 2,3,r with r = 3 to 7; the area pi(1/p+1/q+1/r-1) of the triangle is a case of halves-girard | |
| groups-values | `subjects/groups.md`, 1771 and 1870 | x1x2+x3x4 takes three values under S4, each from 8 moves; in general the number of values divides n!; the three blocks of pairs, and the kernel of order 4 | |
| groups-apart | 1832 | S4 has the series with factors 2, 3, 2, 2; A5 is simple; every simple group whose order is not prime has at least 60 elements | The last: search the library and TauCeti first |
| groups-sylow | 1872 | In S4: three subgroups of order 8 and four of order 3, each kind one conjugacy class | |
| groups-vectors | 1897 and 1911 | The sums of the matrices of the tetrahedron: 3 once, 1 six times, 0 eight times, -1 nine times; their squares add up to 24; no line and no plane through the centre is kept by all | |
| groups-back | What comes back | S4 acts by conjugation on its four subgroups of order 3 as on four things; the three subgroups of order 8 are the stabilisers of the three values | |
| groups-around | Around it | The subgroup of order 2 of the cyclic group of order 4 has no complement; the number of colourings of numbered places up to rotation is the average number of fixed ones | |
| linear-rods | `subjects/linear.md`, before 263 | The steps of the board lead to 36z = 99, and 37/4, 17/4, 11/4 is the only solution | |
| linear-box | 1750 | The determinant is 12, as the six products; x is the determinant with t for a, divided by 12, by the page's reason for any three columns; with s in the last place 5s-3; at s = 3/5 the values fill a plane | |
| linear-kept | 1829 | The three directions with 6, 2, 1, independent; the determinant of M - lambda; 1, 2, 6 are the only eigenvalues; if there is a part along (1,1,1), the directions of the powers tend to it or its opposite | |
| linear-own | 1858 | M^3-9M^2+20M-12 = 0, and the inverse (M^2-9M+20)/12 | |
| linear-axes | 1888 | Trace, sum of the principal 2 by 2 minors, determinant do not change with the basis; 39, 34, 26 read 135/4, 13/4, 1; the shear has only one kept line and no diagonal form | |
| linear-chances | 1907 | From every row of chances p the rows p(M/6)^n tend to (7,8,5)/20, the difference being a sum of multiples of (-1,0,1) and (1,-1,0) with the factors (1/3)^n and (1/6)^n; and, on trust there, Perron's theorem for positive matrices | Perron: search TauCeti; it may stay on trust |
| linear-back | What comes back | Every 3 by 3 matrix with the eigenvalues 1, 2, 6 is similar to M | |
| linear-around | Around it | Modulo 2 the table is singular; exactly 144 of the 12^3 totals modulo 12 come from whole x, y, z; multiplying polynomials by x is injective and not surjective; PQ - QP = c, c not 0, is impossible for finite matrices over the complex numbers, and holds with c = -i hbar on rapidly decreasing smooth functions; two graphs that are not isomorphic with the same eigenvalues | |
