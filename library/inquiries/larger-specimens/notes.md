# Notes on "Two drums"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source, and what was read |
|---|---|
| Kac asked in 1966; Gordon, Webb and Wolpert found the pair in the plane in 1992; convex and smooth drums are open questions | Mårdby and Rowlett, 112 years of listening to Riemannian manifolds, [arXiv 2406.18369](https://arxiv.org/abs/2406.18369), opened, sections 5 and 7. Look for newer results before this goes online |
| Mixing the seven heights | known as transplantation; the entry `geo.drums.transplant`, and Buser, Conway, Doyle and Semmler, [arXiv 1005.1839](https://arxiv.org/abs/1005.1839), opened |
| In the pairs of drums in the plane that are drawn in these works, the drums are made of copies of one piece, have corners and are not convex | what was seen in these two and in [arXiv 1808.10741](https://arxiv.org/abs/1808.10741). It is meant as a report on what was read |
| Seven is the smallest number of things in one piece | `check.mjs`. Equal fingerprints have the same elements that leave everything alone, so one may take a subgroup of $S_n$ with $n \le 6$ in one piece. To give the things other names conjugates the whole calculation, so the check takes one transitive group $G \le S_n$ from each conjugacy class. In $G$ it goes through all subgroups $K$ of index $n$, and compares for each conjugacy class $C$ of $G$ the number of elements of $K \cap C$ with that for the keeper of a thing. This compares the fingerprints: $g \in C$ leaves $xK$ alone exactly when $x^{-1}gx \in K$. As $x$ runs through $G$, every member of $C$ occurs equally often as $x^{-1}gx$, namely $\lvert G \rvert / \lvert C \rvert$ times, and each coset has $\lvert K \rvert$ elements $x$. So $g$ leaves $n \lvert K \cap C \rvert / \lvert C \rvert$ cosets alone. Every $K$ with the same numbers turns out to be conjugate to the keeper in $G$ |
| The two fields of degree seven | derived in the text from the main theorem of Galois theory and Frobenius's theorem on cycles, both from memory. That there is such an extension is not claimed |
| The circle can be heard | the inequality of Faber and Krahn for bounded plane domains with a Lipschitz rim, from memory |
| The smallest picture of a group without commutative normal subgroups can be calculated fast | [arXiv 2501.16039](https://arxiv.org/abs/2501.16039), abstract |

Nothing here is claimed to be new. Put together for this text: the way from the smallest picture to the drums, the seven secrets as the first sight of the mixing, and the use of the same seven committees for the group and for the skin.

## The library

| Theorem | Entry |
|---|---|
| Keepers | `grp.actions.orbit-stabiliser-finite-count` for the number of things |
| Mixing | `grp.extensions.permutation-character`, and the converse `grp.extensions.character-determines-representation` |
| Two drums | `geo.drums.transplant`, `geo.drums.false-hear` |
| One by one is less | no entry yet; it is Burnside's theorem on the table of marks |
| Quaternions | `grp.zoo.q8-minimal-permutation-degree` |
| The renamings | `grp.linear.fano-plane`, `grp.linear.points-and-hyperplanes` |

## Neighbours

The five readings of this inquiry each look at one group: the cube and its diagonals, the five colours of the icosahedron, the committees. Here one question goes through all of them, when two pictures of a group are the same, and it ends outside group theory. The reading on the seven committees counts what the renamings keep by tables of zeros and ones; here the reason is the mixing. The long page "One is left over" counts fixed points in order to find one; here equal counts are not enough. The long page "Through a keyhole" asks how much one must see of a movement in order to know it, so that question is left out here.

## On trust

In the main line these facts are used by link or by name: that there are $168$ renamings, all tones of a rectangle, that the $60$ turns of the icosahedron form a simple group and are the even rearrangements of five things, that equal fingerprints give a mixing, and the complete proof for the drums, which works with integrals and needs no slopes at the sides or corners (`geo.drums.transplant`). "Still open" reports without proof.

## Checked, and not

`check.mjs` tests: the pictures of the cube, their keepers and what they do not show; the clocks; the brick; the seven secrets and the inverse; the number of renamings, their fingerprints on people and on committees, and that no person has the keeper of a committee; that the letters $a, b, c$ generate all $168$ renamings; both drums, their gluing and their colouring; the tones of both drums on squared paper with six steps on each leg, calculated for each drum from its own shape, and that the mixture of each of the first twelve tones of the left drum is a tone of the right one; that the drums have different widths; that no two numbers on the cube cover each other; the four pictures in the task on colouring, their fingerprints and that the one with $56$ things has no rim; that the $24$ renamings that keep one person leave no committee alone; that $ab$, $ac$ and $abc$ have the orders $3$, $4$ and $7$; that up to six things in one piece equal fingerprints show the same; the group with $128$ elements and its subgroups. The tones that the piece shows are those of the squared paper, not of the skin. It proves none of the general statements.
