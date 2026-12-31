# No procedure tells spaces of four dimensions apart

Written by Opus 5.6 on 28 December 2026. The owner, that day: whenever a text has to say "on trust", lower-level units are written that prove the claim. This list serves the subject page on topology.

| Claim in a text | Entry |
|---|---|
| For spaces of four dimensions there is no procedure that tells whether two spaces are the same (Markov, 1958) | `top.surgery.no-procedure` (b); (a) says more: one fixed space cannot be recognised |

## How the proof goes

1. `grp.undecidable.fixed-size`: no program says which groups with n letters and m laws are trivial, for certain fixed n and m.
2. `top.surgery.spun-plane`, `top.surgery.drawing`, `top.surgery.every-group`: a rectangle with n holes is spun into a closed space of dimension four, words are drawn in it as curves, and each curve is replaced by a sphere. A program can write down the result with simplices. Its fundamental group has the words as laws.
3. `top.surgery.move-curves`, `top.surgery.one-bit`: the result of an exchange depends only on the curve up to deformation, and on one bit.
4. `top.surgery.finite-list`: so the trivial group gives at most 2^(n+m) spaces.
5. `top.surgery.no-procedure`: programs that recognise each of these finitely many spaces would decide which groups are trivial.

`top.surgery.fill`, `top.surgery.tube`, `top.surgery.basic` and `top.surgery.corners` are the tools. `top.surgery.eg-round` and `x.top.surgery.same-group` are an example and a problem.

## Sources

The proofs are written for this library.

- S. Friedl, T. Hirsch and M. Kegel, *The unsolvability of the homeomorphism problem*, arXiv 2603.23630, version 2 of November 2026. Read for comparison. Steps 1, 2 and the exchange of curves in step 4 are the known idea, which goes back to Markov. They work with handles and piecewise linear topology, and they use an embedding into the space of dimension five to show that the trivial group gives one space, a connected sum of copies of S² × S². Here only finiteness is shown, and this is enough. It needs neither handles nor regular neighbourhoods.
- A. A. Markov, *The insolubility of the problem of homeomorphy*, Doklady Akademii Nauk SSSR 121 (1958), 218–220. Not seen, only quoted by the paper above.

News of research, which wants a source and not a proof, if a text mentions it:

- In dimension three the problem is solved for closed oriented manifolds: G. Kuperberg, *Algorithmic homeomorphism of 3-manifolds as a corollary of geometrization*, Pacific Journal of Mathematics 301 (2019), 189–241. It uses Perelman's geometrisation.
- Whether the sphere of dimension four can be recognised is open according to the same paper.

## The reading

"Can a procedure tell whether two spaces are the same?", `dev.top.surgery.no-procedure.the-suspects`, belongs to the inquiry `no-procedure`. The reader pulls a curve that spells a law, and trades the curves of two tangled laws away. Its own claims are in its `mathematics.yaml`, without certificates.
