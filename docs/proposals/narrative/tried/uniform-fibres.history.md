---
level: treatise
unit: uniform-fibres
way: history
title: The same number over every point
question: How did these five questions come to belong together?
---
They met in one autumn, in Paris in 1845, and most of what matters was printed on two Mondays in November.

## September 1845 | A referee takes an interest

@ index
Joseph Bertrand has sent the Academy of Sciences a paper. It asks how many different values an expression in $n$ letters can have when the letters are permuted. Augustin-Louis Cauchy is one of three who have to judge it. He is fifty-six, he worked on just this question thirty years earlier, and he begins to write. From the middle of September he fills the Academy's weekly reports with it. A few months later it is over.[^neumann]

[^neumann]: P. M. Neumann, *On the date of Cauchy's contributions to the founding of the theory of groups*, Bulletin of the Australian Mathematical Society 40 (1989), pp. 293–302. He shows that all of Cauchy's work on groups belongs to these months. That refereeing Bertrand set it off he calls "a little more speculative". [The paper](https://doi.org/10.1017/S000497270000438X)

## Monday, 3 November | Four of the five

Cauchy never says "group". He has a function $\Omega$ of $n$ letters and the *système de substitutions conjuguées* that leave it as it is. But all that matters is there.

@ fibres
**The same number.** If $M$ substitutions leave $\Omega$ alone and it has $m$ different values, then $mM = 1 \cdot 2 \cdots n$. Over each value stand equally many substitutions.[^p371]

@ coset-actions
**The values are moved.** Then he takes a *second* system and lets it act, not on the letters, but on the values $\Omega, \Omega', \Omega'', \dots$ Today we should say that the values stand for the cosets of a subgroup, and that a group moves them about. The next step rests on this one.

@ fixed-points
**A remainder.** If one substitution of prime order $p$ is applied to the $m$ values, and $k$ of them do not change, then $m - k$ is divisible by $p$. He tries it on a case where everything can be counted, and Wilson's theorem on $1 \cdot 2 \cdots (p-1)$ falls out.[^p383]

@ orbit-counting
**An average.** Let the substitutions carry any letter to any other, and count for each of them the letters it leaves alone. The sum is $M$, the number of the substitutions. In other words, on average they leave one letter alone.[^p386]

[^p371]: C. R. Acad. Sci. Paris 21 (1845), p. 972; Œuvres (1) IX, pp. 371–372. [The volume](https://archive.org/details/oeuvresdaugus109caucrich)
[^p383]: Œuvres (1) IX, p. 383, formulas (19) and (20).
[^p386]: Œuvres (1) IX, p. 386, formula (14). It is more general; this is the case $l = 1$, for one orbit.

## Monday, 10 November | The fifth

@ index
A week later comes the report on Bertrand. An expression in $n$ letters that has more than two values has at least $n$, except when $n$ is four. So, apart from $n = 4$, the symmetric group on $n$ letters has no subgroup whose index lies strictly between two and $n$.

Bertrand's proof needs a prime above $n/2$ and not above $n - 2$. For $n = 6$ there is none, and that case had been settled long before. Is there one for every larger $n$? *Cela est extrêmement probable*, says the report, and by the tables it is so up to six million.[^p407] A question about how letters can be exchanged had turned into one about prime numbers. It has since been answered with yes, and it is still called Bertrand's postulate.

[^p407]: Œuvres (1) IX, pp. 405–407, signed for the commission of Poinsot, Lamé and Cauchy.

## 1887 to 1979 | The average loses its author

@ orbit-counting
Georg Frobenius gives the average for any number of orbits in 1887. Ten years later William Burnside takes it into his book on finite groups, and says that it belongs to a series of formulas "due to Herr Frobenius". In the second edition, of 1911, it is Theorem VII, and the note is gone.[^burnside] It came to be called Burnside's lemma. In 1979 Peter Neumann published a paper with the title *A lemma that is not Burnside's*.[^neumann2] The name has survived it.

[^burnside]: W. Burnside, *Theory of Groups of Finite Order*, first edition, 1897, §§118–119, pp. 165–166, and second edition, 1911, §145, pp. 190–191. We compared the two. [1897](https://www.gutenberg.org/ebooks/40395), [1911](https://archive.org/details/theoryofgroupsof0000wbur_z2s4). Frobenius: Journal für die reine und angewandte Mathematik 101 (1887), p. 288, as Burnside cites him.
[^neumann2]: The Mathematical Scientist 4 (1979), pp. 133–141.

## Why they belong together

Because they met in one autumn, in the work of one person and in the paper that person had to judge. Two of them come from letting a group move the values of an expression, the others from counting values or letters. Today all five can be asked of one thing, a group that moves points: how many elements lie over each point, how the points are moved, how many are left alone on average, how few there can be, and what remains when their number is divided by a prime.

## Around it

- **Before it.** Lagrange's count, with its mistake, and the rows of Abbati. `fibres`
- **In the same months, unprinted.** Galois's great memoir of 1831. It came out at the end of the next year. `quotients`
- **After it.** In 1872 Sylow finds subgroups whose order is a power of a prime. Today one lets the group move its own subsets to find them. `at-a-prime`
