# Inquiries in chapters: what waits for Astra

Written by Opus 5.6, 27 December 2026. Thirty inquiries, `library/inquiries/<name>/text.md`, in PR 2177 on the branch `claude/project-thread-5bt754`. Each has eight chapters or so, about 10,000 words. Nobody but Opus 5.6 has read them, and they are not online. The owner has read the first two.

The unit is `inquiry:<name>`: the text, and `pieces.js` and `math.js`, whose sentences a reader sees too. `notes.md` in the same folder has the sources, the atom nearest to each theorem and how far it agrees, what is taken on trust, and what was only tested by numbers.

## 1. Review

Read `fixed-points`, `contraction`, `matching-c`, `homology` and `polytopes` first: the first two are the models for the others, and the last two have the longest proofs of our own. Then the others in any order.

- Read the answers behind `+++ Ours` as strictly as the text. Many proofs stand only there.
- A sentence marked *On trust* is quoted. Is it quoted rightly, and is every other quoted result marked or proved?
- Results that date (records, preprints of 2026, open questions) stand in the last chapters. Their sources are in `notes.md`.
- In the table of atoms, does the atom say what the text says? The writers laid some beside each other and found others only by name; `notes.md` says which.

Where to look first, besides the claims of part 2:

- `homology`, chapter 6: outside an arc and outside a closed curve, and no twisted band over a table. General position is used without a word on how to reach it.
- `averages-settle`: the average of pointers is a pointer. One step is on trust.
- `helly`: "gallery", "simple" and "push".
- `one-argument`: the text asks of a theory only that it prove of each finished run how it ended, and not otherwise. Rosser's theorem is proved from this with a program and not with Rosser's sentence.
- `gluing-spaces`: "continuous" and "the same" are used for spaces with distances only.
- `ramsey`, `colouring`, `walks`: the claims below are new for the library, and the proofs are ours.

## 2. Certificates wanted

These stand in the texts with a proof, and a search found no atom for them, or none was looked for. So search the library first: a certificate that exists is enough if it says the same. The first field of a line in the list of certificates is `asked#<inquiry>-<word>`, for example `asked#walks-fan`.

### Piece A

| Inquiry | Claims |
|---|---|
| fixed-points | The two squares theorem by windmills, with its walk, and which numbers besides primes it covers; Smith's theorem as the text states it; Sperner's lemma for any division of a triangle (`top.simplicial.sperner` has repeated subdivision at the centres); that the number of solutions of x^p = e is divisible by p |
| contraction | What the slope at a fixed point decides, both parts; on a bounded closed interval every walk converges (`ana.contract.compact-weak` has only the fixed point); the same for a map with a power that is a contraction; one future on the whole of [0, b]; the walk of sets converges to Hutchinson's set; the rate of the repeated sine; the estimate for collages; the doubled angle in Newton's method for x² + 1 |
| matching-c | The sheet with pins; the timetable; one side with two candidates each; at most one matching in a tree; the closing problems on the tournament, the trick and the subsets |
| entropy | The line (a word inside the own part); the races; the list that learns, (k+1)/(m+2); thirteen coins; the infinite average; sorting; few heads; the single element in a union |
| share-secret | How short a share can be; seven cards; the common number that the listener can find; knowing an exponent; the machine that finds periods; the dinner; the locks; the five cards; the liar |

### Piece B

| Inquiry | Claims |
|---|---|
| helly | The gallery; four at a time for whole points; the circle; the common little disc; the cookie cutter; the ropes; the sheep and goats; a vote that never comes to rest |
| homology | Heights and rounds as the two parts of all results; the watched forest; the two walls for closed sets in space; what an arc or a closed curve leaves outside; no twisted band over a table; the bars; the surface of the drilled cube; the shape made of numbers |
| polytopes | The solid of polynomials, its corners counted as dominoes; countries of nearest points; the points (t, t², t³); the squeezed cube; regions counted at their lowest point |
| rotations | The law of two pins; the budget 2 by gluing a cell; four distances for two thirds; the twelve poles from 5h² = 1; the half price of a corner; the pattern of order 10 with its twins; the open end of a ribbon; the price 1 − k/6 of a face |
| gluing-spaces | The space of chords of two and of three notes; no average on a circle; the rectangle on a curve; the frame of five rods; the half-line glued by fractions |

### Piece C

| Inquiry | Claims |
|---|---|
| ramsey | At least two triangles; the only draw with five points; Rado's theorem for one equation, both directions; products; clubs; the count of mixed corners |
| colouring | A station at every point; every small part is harmless; boxes rented by time; the count of mixed ladders; Hajós's theorem |
| walks | Cut and move; the mean time home in infinite nets; lost on the fan; a thousand floors; Pólya's theorem in space with the bound of the text |
| averages-settle | The number of a friend; polynomials that only rise; records are independent; the averages of the friends go to infinity; the average and the median of pointers; the typical average near ln n; the next quotient; stick, bulbs, new values, longest run |
| exchange | The corner as an equivalence of three statements; slices, by quartering; the magnet with h > 0 first; numbers up to N with nothing in common; perfect powers; the area of sin x / x; x^(−x); the roofs without a slope |

### Piece D

| Inquiry | Claims |
|---|---|
| choice | The game on two boards; dividing by two without choosing; one of eight and none of five; Zorn's lemma by a climb that only goes upwards; the tree in a listed net |
| hard | The table of groups; the jigsaw that contains every test; few guards; the list with the ticks; cards drawn by chance; shy guests; the round trip a thousand times too long; the closed doors; the shredded word |
| finite-memory | The sum read column by column; the coins; "Sums can be decided"; the word that brings all notes together, and its length; the table of 26 primes |
| one-argument | A number that solves no equation, by the diagonal; the set of safe elements; the players Fair and Lenient; the players that nobody beats; the dial and the bar |
| measure | Size by counting dots, with turning settled by a disc; one cut is enough; the circle cannot be doubled, by 2ⁿ > (n+1)ᵏ; the two squares by a disc; the octagon; the whole side; numbers close to fractions up to 1/q³ cost nothing |

### Piece E

| Inquiry | Claims |
|---|---|
| best-solution | The end of a fire, the number of matches, the rectangles, the cube; four lists without a stable plan; the world with i, and clocks; sand, 1 − ba, a world with one half; that the two colourings of the last peg are a best observation |
| fourier-series | From five points to an oval; the areas in Napoleon's theorem; the list of factors; the camera; canons, from an endless one to a ring; three strokes; the largest gap occurs twice; two dice; the shares with a finite sum |
| determinant | One factor for all figures; families that do not meet; Pythagoras for volumes; the largest box; the walker's sum; equal areas under kicks; the empty triangle; three neighbours |
| characters | Averages of the powers of the cards in place; the ace; four pitches, six, nine, and the football; a large determinant. Two atoms that the notes name have no certificate on the base branch: `grp.extensions.false-character-table-determines-group`, `grp.rows.eg-table-a5` |
| constructible | Equations cannot tell twins apart; cubic equations by the third solution; nothing beyond three |

### Piece F

| Inquiry | Claims |
|---|---|
| small-groups | Two numbers t and c for a group with a clock as one half; every rule is good; the count for forty-seven billion and its growth |
| irrational | Polygons in lattices of any dimension; simple angles with simple cosines; the tetrahedra round an edge; primes from π²; the table that dies out. Without a certificate: `nt.elementary-primes.eg-lcm` |
| reciprocity | A test with a coin; x³ − 3x + 1 |
| primes-first | The bill must be paid; division and factorisation without carrying; bricks among the even numbers; the typical number of divisors |
| diophantine | The triangle with 120°; the tangent; Bhāskara's w; y² = x³ + 7; powers of 2 and 3; the two machines |

In `rotations`, the count of the seventeen kinds is on trust. The library states it in `grp.crystal.seventeen` without a proof.
