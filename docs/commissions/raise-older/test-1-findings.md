# Test 1: what a second check still found

Written on 2 January 2027 by fresh Opus 5.6 readers, each on a copy of the finished page in which three false sentences had been planted. All nine were found; they are not in the pages and are left out here.

**If you review one of these pages independently, do not read on.** Your list is compared with this one.

What follows stands in the finished pages. The lanes groups-3, linear-1 and numbers work in their own part, in the pull request they have. Check each finding on the text first. Make small corrections only and move no section, because the owner is reading these pages. Let a fresh subagent read the corrections, and enter them with `tools/quality.py`. What you do not follow goes into the pull request with the reason.

If Astra's reviews of these pages appear on the pull requests, they concern older commits on purpose. Mend what is still there, answer the rest, and leave the comments standing.

## dev.grp.cosets.lagrange.equal-cosets (PR 3864, 253cc57e7)
1. BLOCKING. "Twelve notes", the question and its answer. "Every chord of four notes … when does it give no more than three?" and "only a subgroup can promise this". {1,4,7,10} and {2,5,8,11} also have only three copies and are no subgroups. Ask about "every chord of four notes that contains C", and answer "among the chords with C only a subgroup can promise this".
2. SHOULD. "Counting": the index is defined only for finite G, but "index 2" and "index 3" in Z and the tower law use it for infinite groups. Say "In every group, finite or not, this number is called the index".
3. SHOULD. "A piece that clashes" passes silently from pieces with e to any non-empty set, and back in the table. Say "Here the piece need not contain e".
4. SHOULD. After the drills `fault`, "For the rectangle R the fibres are not the copies" comes without a connection. Move it directly after the written question.
5. MAY. "To multiply by z turns that circle and stretches it": for |z| < 1 it shrinks.
6. MAY. Fibres are introduced as non-empty pieces; the counting rule then speaks of fibres that are not empty.
7. MAY. Candidate problem, `found`: "a few elements missing" should be "fewer than a third".

## dev.lin.spaces.span.what-is-reached (PR 3865, 1ef5f7fb2)
1. SHOULD. "Where one cannot divide": "2 plus a multiple of 4 is losing, but the odd steps lie in neither set" reads as if the odd steps did not lose. Say "But the odd steps lose too, and they lie in neither of the two sets".
2. SHOULD. "There is no third case": with closed folds the decisive step of the main theorem is missing (λ ≠ 0, since t is not in R, and so e = λ⁻¹(t − r)). Say it after the italic sentence.
3. SHOULD. "One line forbids it": that the halves add like even and odd numbers is shown only in the fold. Add "for the two t cancel, since t + t = 0".
4. SHOULD. "Two players on one board": "In the room they can both make lamp 3 alone". No room has been mentioned.
5. SHOULD. Caption of `levels`: the space is that of the states of three lamps, not "of three dials".
6. SHOULD. Caption of `halves`: the "heavy" edges are drawn 1.1 wide, the others 1.
7. MAY. "With dials a board has infinitely many states" is false before the first dial. "You will not succeed" stands directly under the tool that lets the reader try. The theorem of "There is no third case" gets no name to search for. `x.lin.spaces.even-odd` is cut into parts.

## dev.nt.division.linear-equation.reached-from-two (PR 3863, 3250f1332)
1. SHOULD. Nothing says why the page leaves the coins for 1071 and 462. Ask first whether 97 and 101 reach 1, and what is reached from two numbers that do not.
2. SHOULD. `own-pair.tsx`: the text asks how the last square fits along the sides, and the tool prints the answer ("room for exactly 15 and 11 of them") in its first state.
3. SHOULD. "If a positive number t divides a and b, and is reached from them, then it is the greatest common divisor" is told. The old page asked it.
4. MAY. The books view says "add the way back (11, −15)" where the last line shows −11, 15. The drill `third-coin` stands before its section. The letter c has two meanings in one answer of `again.yaml`. `figures/first.svg` is no longer used.
