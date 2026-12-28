# Sliding tiles and lens spaces

Two theorems that pages of the levels 4 and 5 took on trust, developed on the owner's word of 28 December 2026 ("Work on 1 and 2"). Written by Opus 5.6.

## Sliding tiles on a graph (`comb.nets`)

R. M. Wilson, "Graph puzzles, homotopy, and the alternating group", Journal of Combinatorial Theory, Series B 16 (1974), 86–96. The paper was not opened. The proof is our own arrangement of known means: the commutator of two rounds, Jordan's theorem on primitive groups with a 3-cycle, and ears.

- The puzzle and its group: `comb.nets.puzzle`, `comb.nets.group`.
- Two places joined by three ways: `comb.nets.theta`. The computation that leaves only small cases is in its proof.
- The theorem: `comb.nets.wilson`.
- The exception as a projective line over the field with five elements: `comb.nets.seven`.
- What fails if one vertex separates the graph: `comb.nets.false-connected`.
- The problem `x.comb.nets.ring`: one more line in a ring.

`library/evidence/replays/comb.nets.py` goes through all of this for small graphs.

## Lens spaces (`top.lens`)

That 5,1 and 5,2 differ was proved by J. W. Alexander in 1919 (Transactions of the American Mathematical Society 20, 339–342). The paper was not opened. The proof here counts zeros of a map between two maps of the sphere that respect a turn. It gives more than Alexander's result: the two spaces are not even homotopy equivalent.

- The degree of a map of a sphere, with the product rule: `top.degree.sphere`, in the family on degrees.
- The spaces, their group, and which numbers give the same space: `top.lens.space`, `top.lens.group`, `top.lens.same`.
- Two filled rings: `top.lens.two-rings`. It joins the description on the page about topology with the one as a space of orbits.
- Maps that respect a turn: `top.lens.equivariant`. The condition on q: `top.lens.square`.
- 5,1 and 5,2: `top.lens.five`, with the refuted claim `top.lens.false-group`.
- The problem `x.top.lens.primes`.

Not proved here: that L(p,q) and L(p,q') are homeomorphic only in the cases of `top.lens.same` (Reidemeister 1935, Brody 1960), and that the condition of `top.lens.square` is also sufficient for a homotopy equivalence (Whitehead 1941).
