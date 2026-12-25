---
level: inquiry
unit: fibres
way: history
title: Uniform fibres
question: Why is something counted the same number of times over every point?
---
Lagrange stated the number in 1771. The rows that prove it came thirty years later, though Euler had already used such rows for remainders. Galois wrote down the pieces of a group in 1832, their name took another sixty years, and what a piece is came last of all.

## 1771 | A right theorem with a wrong example

@ orbit-map
Lagrange wants to know why equations of degree three and four can be solved and those of degree five resist. He takes an expression in the roots, permutes the roots in all ways, and asks how many different expressions come out. From $x'x'' + x'''$ one gets three, for only the choice of the root that stands alone matters. If the expression does not change under some of the permutations, he writes, there will be fewer.

He gives an example. Let the expression stay the same when $x'$ is replaced by $x''$, $x''$ by $x'''$ and $x'''$ by $x'$. Then, he says, *toutes les autres racines seront aussi égales deux à deux*, all the others too are equal in twos, and the number is halved.[^lagrange]

It is not halved. What he describes must be done three times before everything is back in its place, so the expressions are equal in *threes*. The slip shows what was missing. Whatever leaves an expression alone may be repeated, undone and combined, and it is the number of all these together that counts. For this whole there was no word yet. The theorem, that the number of values divides $1 \cdot 2 \cdots n$, is true.

[^lagrange]: J.-L. Lagrange, *Réflexions sur la résolution algébrique des équations*, art. 97, Œuvres III, p. 370. In the memoirs of the Berlin Academy for 1770 and 1771. That the first case is "partly wrong" is noted by R. L. Roth, *A History of Lagrange's Theorem on Groups*, Mathematics Magazine 74 (2001), p. 102. [The volume](https://archive.org/details/oeuvresdelagrang03lagr)

## 1802 | Rows

@ equal-cosets
Pietro Abbati writes a letter to Paolo Ruffini and proves it. He sets the expressions out in a rectangle. The first row holds those equal to the given one. The next begins with one that has not yet occurred, and so on. Every row is as long as the first, and no two rows share anything.[^abbati]

Euler had laid out such rows forty years before, for the remainders of powers on division by a prime. So he had one case of Lagrange's theorem before Lagrange.[^euler]

[^abbati]: Roth, p. 103, who follows H. Burkhardt in calling it the first complete proof. We have not seen the letter itself.
[^euler]: L. Euler, *Theoremata circa residua ex divisione potestatum relicta*, written 1758 to 1759, printed 1761. After Roth, p. 105.

## 1832 | Pieces

@ equal-cosets
On 29 May, on the eve of the duel, Évariste Galois writes to Auguste Chevalier. When a group $G$ contains another, $H$, he says, $G$ can be divided into groups, each of which is obtained by performing one and the same substitution on the permutations of $H$:

$$G = H + HS + HS' + \cdots$$

It can also be divided from the other side, $G = H + TH + T'H + \cdots$, and *ces deux genres de décompositions ne coïncident pas ordinairement*.[^galois] Now the pieces themselves are there, on the page, and there are two kinds of them. He calls them "groups" like the whole. They have no name of their own, and only one of them is a group in our sense.

[^galois]: É. Galois, *Œuvres mathématiques*, Paris 1897, pp. 25–26. "These two kinds of decomposition do not ordinarily coincide." [The text](https://www.gutenberg.org/ebooks/40213)

## 1895 and 1910 | A name

In his textbook Heinrich Weber calls the pieces *Nebengruppen*, groups at the side.[^weber] In English G. A. Miller writes *cosets* in 1910, and we know of no earlier use.[^miller] By then the pieces had been in print for a lifetime.

[^weber]: *Lehrbuch der Algebra* I, 1895. After Roth, p. 106.
[^miller]: Quarterly Journal of Pure and Applied Mathematics 41 (1910), pp. 362–364, by the list of [earliest known uses](https://mathshistory.st-andrews.ac.uk/Miller/mathword/c/).

## 1958 | What a piece is

@ origin
A coset is not a group, and to say only what it is not is little. Serge Lang and John Tate publish *Principal Homogeneous Spaces over Abelian Varieties*. The things in the title are sets on which a group moves every point to every other in exactly one way, so that they look like the group from each of their points, and have none that is the first.[^tate] In geometry such a set may have no point at all that is given by the numbers one is allowed to use. A coset always has one, and the difficulty is only that nothing singles it out.

[^tate]: American Journal of Mathematics 80 (1958), pp. 659–684. The words are older than this paper; by whom they were first used we have not established. Today one also says *torsor*.

## What history does not say

@ product-size ambiguity without-finiteness
It did not go the way one learns it. The general count came before its proof, and here the proof comes first. And three of the questions in this inquiry have no date above, those about the products $HK$. We have found no source for who first asked them, and so nothing is said.

## Around it

- **Before it.** The word "group" itself, which Lagrange lacked. `groups`
- **At the same time.** In 1845 Cauchy comes back to Lagrange's theorem, and in a few weeks goes far beyond it. `uniform-fibres`
- **After it.** Galois's two decompositions. When they agree, the pieces can be multiplied. `quotient-group`
