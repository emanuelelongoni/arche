---
id: dev.chem.shapes.six-alike.ladenburgs-prism
title: Which shapes pass the same test?
status: draft
commission: the reading "same-test" of the inquiry "count-isomers" in docs/proposals/levels
checks: dev.chem.shapes.six-alike.ladenburgs-prism/checks/
mathematics: dev.chem.shapes.six-alike.ladenburgs-prism/mathematics.yaml
assumes:
  - {atom: chem.shapes.third-change, capability: apply}
---

In 1876 a book on benzene appears in Brunswick. Its author, Albert Ladenburg, admires Körner's work, which has just told the three dibromobenzenes apart. But he adds a remark. Körner, he writes, bases his conclusions on the hexagon alone. ["I shall show here, however, that they can also be carried over to the prism."][^book]

[^book]: *Read in the original:* [*Theorie der aromatischen Verbindungen*](https://archive.org/details/theoriederaromat00lade), pages 38 to 40, our translation. The book has the prism and the hexagon side by side for every step.

He means a prism like a short column with a triangular base: three atoms above in a triangle, and three under them. Here too each of the six places is like every other.

:::write guess line
Somebody makes thousands of substances from benzene and counts them carefully. Will the numbers at some time show whether it is a hexagon or a prism? Yes or no, and why do you think so?
:::

## The numbers of the prism

Number the corners as Ladenburg did. Above are $1$, $3$ and $5$, and under them stand [$4$, $6$ and $2$][^prism].

[^prism]: ![prism]
  The hexagon and the prism with the same numbers. The place under $1$ is $4$, the place under $3$ is $6$, and the place under $5$ is $2$.

:::pause
Change two places of the prism in the same way. Which kinds of pairs are there, if a mirror image counts as the same?
+++
Two corners of one triangle, like $1$ and $3$. The two ends of an upright edge, like $1$ and $4$. And the two ends of a diagonal on one of the side faces, like $1$ and $2$. So there are three, as in the hexagon.
:::

Three again. Now the third change. Take the upright edge from $1$ to $4$. The four other corners can all be taken to one another, by exchanging above with below and the left with the right. So there is one product, as from the opposite pair in the hexagon. The diagonal gives two, and the pair in one triangle gives three. Körner's three bottles would have had the same numbers.

This is not chance. Look at the figure once more. The neighbours in the hexagon, $1$ and $2$, then $2$ and $3$, and so on round the ring, are in the prism the ends of the diagonals. And the diagonals are the longest distances between two corners. A symmetry keeps distances, so it takes diagonals to diagonals. *The six diagonals of the prism are a ring of six*, and every symmetry of the prism is a symmetry of this ring.

:::pause
How many ways are there to take a ring of six to itself? Which of them come from symmetries of the prism?
+++
The place $1$ can go to any of six places, and then $2$ to one of two neighbours. The rest follows, so there are twelve. The prism has all twelve: three turns about its axis, each of them alone or with above and below exchanged, or with a reflection in an upright plane, or with both.
:::

So hexagon and prism move their numbered places in exactly the same ways. Whatever you put on the places, and however often you go on changing them, the numbers are the same.

There is a third shape of this kind, and it is Körner's own. In [a footnote][^footnote] he warns the reader that nobody knows whether the six hydrogens lie in one plane. They might as well lie by turns a little above and a little below, in [two planes][^planes].

[^footnote]: *Read in the original,* page 122 of the reprint. He says there that the facts justify the hexagon only as a projection. The idea of the two planes, he says, is from 1869.

[^planes]: ![planes]
  Six places, by turns above and below the corners of a hexagon. If the height is just right, this is a regular octahedron. Otherwise it has the same twelve symmetries as the hexagon.

:::atom chem.shapes.six-alike | Three shapes that no count can tell apart
Take the corners of a regular hexagon, the corners of an upright prism over an equilateral triangle, or six places by turns above and below the corners of a hexagon, but not as a regular octahedron. The symmetries of all three move the numbered places in the same twelve ways. So for any labels they have equally many forms, if mirror images are not told apart.
:::

::drills ring

## Left and right

The last words of the box are not there for nothing. Your hands are mirror images of each other, and no turn makes a left hand into a right one. If a molecule has this property, there are two substances. They melt at the same temperature and have the same weight. But there is a way to tell them apart. Certain light, sent through them, is [turned to the left by one and to the right by the other][^light], by equal angles.

[^light]: *Measured.* The light must be polarised, so that it swings in one direction only. What turns is this direction. Pasteur separated such a pair by hand in 1848, sorting crystals.

We call such a form *handed*. When is it?

:::atom chem.shapes.mirror | When a form differs from its mirror image
A labelled shape can be turned so that it covers its mirror image exactly if some symmetry that is not a turn leaves all labels unchanged. So if all places lie in a plane, nothing is handed.
:::

:::pause
Why can nothing in a plane be handed?
+++
Hold the mirror in the plane itself. The reflection moves no place at all, so it leaves every labelling unchanged. (All atoms have to lie in this plane, also those that we do not change.)
:::

Now look for a form of the prism that is handed. The upright edge will not do: the plane half-way between the triangles is a mirror. Two corners of one triangle will not do either. But [the diagonal][^diagonal] is left.

[^diagonal]: ![diagonal]
  Two equal groups at the ends of a diagonal, and the mirror image. No turn takes one to the other.

:::pause
Which of the twelve symmetries of the prism leave the pair of the places $1$ and $2$ unchanged? Is one of them a reflection?
+++
Beside doing nothing there is one that exchanges $1$ with $2$, $3$ with $6$ and $5$ with $4$. It is the half turn about the line through the middle of the side face with the corners $1$, $5$, $4$, $2$. This is a turn and not a reflection. So the form is handed.
:::

So here the two shapes differ at last. If benzene is flat, each of the three bottles holds one substance. If it is a prism, the neighbours of the hexagon would be a pair of left and right, and there would be [four substances][^four] with two equal changes.

[^four]: The same holds for the two planes, and with the same pair of places. Counting left and right separately, the prism and the two planes also agree in all numbers.

::drills hands

## Nobody found the fourth

This was noticed soon. Van 't Hoff, who had brought left and right into chemistry, wrote that his theory [gives the hexagon a certain preference][^hoff]. Among the immense number of substances of this kind that are found in nature, he says, there is not one that turns the light. And Le Bel had tried in vain to separate such a substance into two.

[^hoff]: *Read in the original,* in the English edition: [*Chemistry in Space*](https://archive.org/details/chemistryinspace00hoffuoft), Oxford 1891, page 85. The substance was orthotoluidine. It has two different groups at neighbouring places. On a prism it would be handed.

:::pause
Is this a proof against the prism? Compare it with Körner's argument.
+++
No. Körner needed only products that he had found. Here everything depends on something that was not found. Perhaps the two hands were there and could not be separated, or changed into each other too quickly. It is a good reason to prefer the hexagon, and it becomes better with each failed attempt. It does not become a proof.
:::

And even if the fourth substance had been found, it would not have shown a prism.

:::atom chem.shapes.false-shape | Do the numbers of forms determine the shape?
If two shapes with six places have equally many forms for every choice of labels, with left and right counted separately, then they are the same shape.
:::

:::write refute short | Refute it
Which two shapes show that this is false? What tells you that they are not the same?
+++
The prism and the two planes. Their symmetries move the places in the same twelve ways, and the same six of these are turns, so all counts agree. But in the prism each place has two others at the greatest distance, along the diagonals of the side faces. In the two planes each has only one, the place opposite to it.
:::

:::recall guess
This was your guess.
:::

So the answer is no, for two reasons. If one does not tell left from right, no number distinguishes these shapes. If one does, the hexagon is distinguished from the others, but by a substance that is missing.

## How it was decided

In 1928 [Kathleen Lonsdale][^lonsdale] reported what X-rays say about crystals of a benzene in which all six places had been changed in the same way. The strengths of the reflected rays tell where the atoms are, and the ring was a flat hexagon.

[^lonsdale]: *Reported.* [Her letter to *Nature*](https://doi.org/10.1038/122810c0), 1928, and [the full paper](https://doi.org/10.1098/rspa.1929.0081), 1929, on hexamethylbenzene. We have not read the papers.

And the prism? It exists. In 1973 Katz and Acton [made a substance][^prismane] with the molecule that Ladenburg had drawn, six atoms of carbon and six of hydrogen at the corners of a prism. It is a different substance from benzene. So Ladenburg's picture was not nonsense. It was the picture of another molecule, and nobody had one of its kind to compare.

[^prismane]: *Reported.* [*Synthesis of Prismane*](https://doi.org/10.1021/ja00789a084). We have not read the paper.

:::write whole-proof proof | Flat and not flat, with nothing in front of you
Prove the two halves of the argument. First: if all places of a molecule lie in one plane, no form is handed. Second: on the corners of an upright prism over an equilateral triangle, put two equal labels at the ends of a diagonal of a side face. This form is handed.
+++ hint
For the second half, find all symmetries of the prism that leave the pair unchanged. The labelled diagonal lies in one side face only.
+++
If all places lie in a plane, the reflection in this plane moves none of them. So the mirror image of any labelling, made with this mirror, is the labelling itself.

Now the prism. Let the labels be on $P$ above and $Q$ below, in the side face $F$. A symmetry $s$ that leaves the labels unchanged takes the pair $P,Q$ to itself, and so it takes $F$ to itself. If it fixes $P$ and $Q$, it fixes the two other corners of $F$ as well, because the corner under $P$ goes to the corner under $P$, and the same holds for the corner over $Q$. Then it also fixes the two corners outside $F$, since it cannot exchange above with below. So it is the identity. If it exchanges $P$ with $Q$, it exchanges above with below, and is the only symmetry that does so, because two of them would differ by one that fixes $P$ and $Q$. The half turn about the line through the middle of $F$, perpendicular to $F$, does this. So only turns leave the labels unchanged. If a turn $t$ took the mirror image $m$ of the labelling back to the labelling, the reflection followed by $t$ would leave the labels unchanged, and it is not a turn. So there is no such $t$, and the form is handed.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | A molecule keeps its shape, and its places are equal. |
| **Follows** | Hexagon, prism and two planes agree in all counts without left and right. Nothing flat is handed. |
| **Measured** | That handed molecules turn the light. X-rays gave the flat ring. |
| **Not found** | A left and a right form of a benzene with two neighbours changed. |
| **Ends where** | a molecule changes its shape quickly. Then one finds only what is common to all its shapes. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- After a successful test ask which other pictures would have passed it.
- Counting sees only how the symmetries move the places, and not the places themselves.
- To compare two shapes, look for something that every symmetry must keep, like the longest distance.
- "It has not been found" can make a picture likely. It does not have the strength of "it has been found".
:::

## Problems

:::write rings short | Two mirrors
On the prism put two *different* labels at the places $1$ and $3$, both in the upper triangle. Is the form handed? What if the labels are equal?
+++
With different labels it is handed. A symmetry that leaves them unchanged fixes $1$ and $3$, so it fixes the upper triangle and all other places too. Only the identity does this. With equal labels it is not handed: the reflection in the upright plane through the middle of the edge between $1$ and $3$ exchanges the two.
:::

::problem x.chem.shapes.six-different
