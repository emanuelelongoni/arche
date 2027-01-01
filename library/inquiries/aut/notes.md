# Notes on "Rare because it is symmetric"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source, and what was read |
|---|---|
| Class groups: $43$ of a hundred for $p = 3$, "for the most part still unproven" is our wording, the average for $\mathbb Z/3$ | Ellenberg, [arXiv 2606.06024](https://arxiv.org/abs/2606.06024), March 2026, opened. Look for newer results before this goes online |
| Cohen and Lenstra, 1983 | named in the survey; their paper was not opened |
| Davenport and Heilbronn, 1971 | the survey; their paper was not opened. They treat imaginary quadratic fields ordered by discriminant, and the limit $1$ of the average number of homomorphisms onto $\mathbb Z/3$, as the bound for the discriminant grows, follows from the limit $2$ of the average number of elements $c$ with $3c = 0$ |
| Hall, 1938 | [A partition formula connected with Abelian groups](https://link.springer.com/article/10.1007/BF01199694), title and year only. Hall called the formula "rather curious". The refinement by $m$ is proved in the text |
| Hall, 1936, nineteen copies | [The Eulerian functions of a group](https://academic.oup.com/qjmath/article-abstract/os-7/1/134/1586928), title and year only; the count is proved in `comb.chains.eg-a5` and in the text |
| The bound on groups with $k$ classes: Landau, 1903, not named in the text | Mathematische Annalen 56, as reported in [arXiv 1404.4835](https://arxiv.org/abs/1404.4835) and other papers on the number of classes; seen in a search, not opened |
| Groups with $1024$ elements | the entry `grp.classification.eg-census-of-small-groups`, which reports it from the Small Groups Library |

The count of networks, the law of orbits and stabilisers, the proof that a random drawing with many points nearly always has no symmetry except the trivial one, the probability of a group made of random rules and Hall's formula are all known. The way from five towns to random groups by one single law, and the use of the coloured paper twice (for the probability and for Hall's formula), were put together for this text. None of it is claimed to be new.

## The library

| Theorem | Entry |
|---|---|
| How many forms | `grp.actions.orbit-stabiliser-finite-count` |
| Weights | `comb.series.weighted-shapes` holds the weights of shapes as a series |
| Few classes | `grp.actions.finitely-many-groups-with-k-classes` |
| Polynomials | `nt.functions.irreducible-count` states it for every degree |
| Nineteen | `comb.chains.generate-powers`, `comb.chains.eg-a5` |
| By chance, a strange formula | no entry yet |

## Neighbours

The seven readings of this inquiry ask what the symmetries of one group are: which numbers occur, how one sees them, which come from inside. Here the question is what the number of symmetries is good for. The reading on counting colourings counts shapes; here shapes are weighed, and the text says how the two are connected. The reading `dev.comb.graphs.maps.same-graph` finds the eleven drawings on four points and tests its list by the number of copies; here the scales tell how much is missing before one has found it. New in the library: random drawings without a nontrivial symmetry, the number of group tables, patterns as homomorphisms up to symmetries, groups made of random rules, and Hall's formula.

## On trust

In the main line these facts of the library are used by link: the number of trees, the five groups with eight elements, that a finite commutative group with a power of $p$ elements is a product of cyclic groups and determines the number of pieces of each size, the symmetries of $A_5$, and the number of its generating pairs. The number of symmetries of the quaternions is stated with a link to the reading that finds them. "Still open" reports without proof.

## Checked, and not

`check.mjs` tests: all $125$ and all $1296$ networks, their shapes and symmetries, and that the piece draws each network about equally often; the ways to grow; all $64$ drawings on four points; that every drawing with two to five points has a nontrivial symmetry; for four to six points the bound for the number of moved pairs, and the bound for the probability that a given permutation other than the identity keeps a drawing; the number of shapes for $4$, $10$ and $20$ points; the painted squares; the tables with four letters; the symmetries of the commutative groups with up to nine elements of a power of two or three; the patterns with two to five colours; the random groups against the formula for four choices of $p$ and $n$; Hall's formula for $m \le 3$; the subgroups of index four in $\mathbb Z^3$; the numbers in the problems. The two sides of the scales are compared for $m \le 3$. It proves none of the general statements.
