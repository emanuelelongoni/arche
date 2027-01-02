# Notes on "With a ruler"

Written by Opus 5.6, 2 January 2027.

## Sources

Opened on 2 January 2027, unless it says otherwise.

| Sentence | Source |
|---|---|
| The sieve of Matiyasevich and Stechkin | [Catching primes](https://plus.maths.org/content/catching-primes), Plus Magazine, found by a search and read in extracts. Their own page is no longer there |
| d'Ocagne, 1884, railways | [Nomogram](https://en.wikipedia.org/wiki/Nomogram) |
| von Staudt's numbers from lines | The introduction of arXiv 2408.09370 |
| The figure of Perles; nine is the smallest number | [Perles configuration](https://en.wikipedia.org/wiki/Perles_configuration); Solymosi, [arXiv 2408.09370](https://arxiv.org/abs/2408.09370), introduction read. The coordinates in the text were found here, by sending the line with four points to infinity |
| Figures with fractions are as hard as equations in fractions | Sturmfels, [On the decidability of Diophantine problems in combinatorial geometry](https://doi.org/10.1090/S0273-0979-1987-15532-7), only the record. The text proves one direction |
| Levi 1926; Roberts 1889, Shannon 1979 | [Roberts's triangle theorem](https://en.wikipedia.org/wiki/Roberts%27s_triangle_theorem) for the last two. Levi from general knowledge |
| Eleven lines have no 33 triangles, November 2026 | Parpalak and Utkin, [arXiv 2611.03096](https://arxiv.org/abs/2611.03096), abstract read. A preprint. **This will date** |
| Three points on each line, three lines through each point | Solymosi as above: open in general, done for up to 13 points. **This will date** |
| No method for equations in fractions, two announcements in the autumn of 2026 | Sun, [arXiv 2610.20691](https://arxiv.org/abs/2610.20691), and Bhargava and Burungale, [arXiv 2612.08971](https://arxiv.org/abs/2612.08971), name both. The inquiry `diophantine` says the same. **This will date** |

## Theorems

| Claim | Atom |
|---|---|
| Four points with no three on a line can be taken to any four such points, in one way | `grp.linear.projective-frames` |
| A picture of a line keeps the cross ratio | `geo.infinity.cross-ratio-kept`, only in the reading that is linked |

Everything else that the text proves is in mathematics.yaml. That at most $n(n-1)/3$ fields are triangles through infinity is stated in the text with the proof only hinted at: four lines are needed, because a fourth line meets three of the four triangles that three lines make, and so at least one of the two that share a given piece.

## The figure of nine points

With the corners of a regular pentagon $v_0, \dots, v_4$, the crossings $w_i$ of its diagonals opposite to $v_i$ and the centre $c$, leave out $v_0$ and $w_0$. The line with four points is $v_1, w_3, w_2, v_4$. Sent to infinity it gives the directions of the text, with $c = O$, $w_1 = P$, $w_4 = Q$, $v_2 = S$, $v_3 = T$.

## Neighbours

The readings tell rails, the car on the road, the painting, the short ruler and Desargues, Moulton's plane and the deck of cards; they are linked and not told again. `incidence` tells Sylvester and Gallai, Pappus, Melchior's count and at least four triangles by counting; here it is at least $n$, by sending a line away. The assignments of `projective` ask for maps of the globe, lines with exactly two points, and what a ruler cannot do, so the text does not answer them.

## Readings

An Opus 5.6 subagent that had not written the text read it once with doubt, and read the corrected passages again, on 2 January 2027. Its findings are worked in. No independent review has happened yet, and no claim in `mathematics.yaml` has a certificate.
