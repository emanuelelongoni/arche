# Notes on "Two drums"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026. No paper was opened; what is said here was seen in search results, in abstracts and in the entries of the library.

| Sentence | Source |
|---|---|
| Kac asked in 1966 | Can one hear the shape of a drum?, American Mathematical Monthly 73 |
| The answer after 26 years, the two drums of seven triangles | Gordon, Webb and Wolpert, 1992; the entry `geo.drums.false-hear` with its witness |
| Mixing the seven heights | the method of Bérard and Buser, called transplantation; the entry `geo.drums.transplant` |
| Seven is the smallest number of things in one piece with equal fingerprints | Perlis, 1977, as reported in [arXiv 1610.05600](https://arxiv.org/abs/1610.05600) and [arXiv 2007.13147](https://arxiv.org/abs/2007.13147) |
| No pair of convex plane drums, and none with a smooth rim, is known | the survey [arXiv 2406.18369](https://arxiv.org/abs/2406.18369), and [arXiv 1005.1839](https://arxiv.org/abs/1005.1839), [arXiv 1808.10741](https://arxiv.org/abs/1808.10741). Look for newer results before this goes online |
| The circle can be heard | the inequality of Faber and Krahn, or the area and the length of the rim, `geo.drums.weyl` |
| The smallest picture of a group without commutative normal subgroups can be calculated fast | [arXiv 2501.16039](https://arxiv.org/abs/2501.16039) |

Nothing here is claimed to be new. Put together for this text: the way from the smallest picture to the drums, the seven secrets as the first sight of the mixing, and the use of the same seven committees for the group and for the skin.

## The library

| Theorem | Entry |
|---|---|
| Keepers | `grp.actions.orbit-stabiliser-finite-count` for the number of things |
| Mixing | `grp.extensions.permutation-character`, and the converse `grp.extensions.character-determines-representation` |
| Two drums | `geo.drums.transplant`, `geo.drums.false-hear` |
| Quaternions | `grp.zoo.q8-minimal-permutation-degree` |
| The renamings | `grp.linear.fano-plane`, `grp.linear.points-and-hyperplanes` |

## Neighbours

The five readings of this inquiry each look at one group: the cube and its diagonals, the five colours of the icosahedron, the committees. Here one question goes through all of them, when two pictures of a group are the same, and it ends outside group theory. The reading on the seven committees counts what the renamings keep by tables of zeros and ones; here the reason is the mixing. The long page "One is left over" counts fixed points in order to find one; here equal counts are not enough. The long page "Through a keyhole" asks how much one must see of a movement in order to know it, so that question is left out here.

## On trust

In the main line these facts are used by link or by name: that there are $168$ renamings and that they carry any two people to any two, that the $60$ turns of the icosahedron form a simple group and are the even rearrangements of five things, that equal fingerprints give a mixing, and that a pure tone of the drum has the derivatives at the sides that the folding needs. "Still open" reports without proof.

## Checked, and not

`check.mjs` tests: the pictures of the cube, their keepers and what they do not show; the clocks; the brick; the seven secrets and the inverse; the number of renamings, their fingerprints on people and on committees, and that no person has the keeper of a committee; that the letters $a, b, c$ generate all $168$ renamings; both drums, their gluing and their colouring; the tones of both drums on squared paper with six steps on each leg, calculated for each drum from its own shape, and that the mixture of each of the first twelve tones of the left drum is a tone of the right one; that the drums have different widths; the group with $128$ elements and its subgroups. The tones that the piece shows are those of the squared paper, not of the skin. It proves none of the general statements.
