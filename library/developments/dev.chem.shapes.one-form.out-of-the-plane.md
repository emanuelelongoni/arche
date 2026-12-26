---
id: dev.chem.shapes.one-form.out-of-the-plane
title: Why must carbon reach out of the plane?
status: draft
commission: the reading "four-places" of the inquiry "count-isomers" in docs/proposals/levels
checks: dev.chem.shapes.one-form.out-of-the-plane/checks/
mathematics: dev.chem.shapes.one-form.out-of-the-plane/mathematics.yaml
assumes: []
---

Draw an atom of carbon with its four neighbours. Nearly everybody draws a cross: carbon in the middle and one neighbour above, below, on the left and on the right. The paper is flat, and so is the drawing.

Now let two of the neighbours be hydrogen and two chlorine. On the cross there are [two ways to do this][^cross]. The chlorines can be next to each other or opposite each other.

[^cross]: ![cross]
  Two drawings that no turn of the paper brings together, not even if you turn it over.

This substance, dichloromethane, has been made in great amounts. Only one has ever been found.

:::write guess short | One or two?
Two drawings, and one substance. What would you conclude? Is there something else that could explain it?
:::

In 1874, at the age of twenty-two, Jacobus van 't Hoff concluded that the atoms do not lie as we draw them. We follow his thought, and ask at each step how strong it is.

## If there is only one

Let the four places be somewhere in space, in any way you like. Suppose that there is really only one substance with two equal changes. So whichever two places you change, you get the same molecule, only turned round, or perhaps its mirror image.

:::pause
Call the places $1$, $2$, $3$, $4$. Changing $1$ and $2$ gives the same molecule as changing $1$ and $3$. What does this say about the distances between the places?
+++
Some symmetry of the four places takes the pair $\{1,2\}$ to the pair $\{1,3\}$. A symmetry keeps distances. So $1$ and $2$ are as far apart as $1$ and $3$.
:::

The same goes for any two of the six pairs. All six distances are equal! Which four points have this property? In a plane there are none. Three points with equal distances make an equilateral triangle, and the fourth has to stand over its middle, [at the right height][^build].

[^build]: *Try it.* Four small potatoes or balls of dough, and six toothpicks of the same length. Put a toothpick between every two of the balls. Then try to press the thing flat without breaking a stick.

:::atom chem.shapes.one-form | One form alone makes a tetrahedron
Let four places in space allow only one form with two equal changes, mirror images counted as the same. Then they are the corners of a regular tetrahedron. Conversely, the regular tetrahedron allows only one such form, and with four different labels it has exactly two, which are mirror images of each other. A square has two forms with two equal changes. With four different labels it has three, and none is handed.
:::

:::atom chem.shapes.one-form.proof | A symmetry keeps the distance
The first part you have just seen. For the rest look at the tetrahedron. The plane through two corners and the middle of the opposite edge is a mirror. It exchanges two corners and leaves the two others in place. By such exchanges one can bring the corners into any of the $24$ orders. An exchange is a reflection, two of them make a turn. So $12$ of the $24$ are turns.

Four different labels can be put on in $24$ ways, and no turn except the identity leaves one of them unchanged. So there are $24/12 = 2$ forms, and an exchange takes one to the other. The square has eight symmetries, and all of them are turns if it may be turned over. This gives $24/8 = 3$ forms.
:::

This is more than van 't Hoff needed. He looked for a figure that fits. We see that *no other figure fits*, if there is really only one substance.

::drills four

If there is only one! How does anybody know that? All that is known is that a second one has not been found.

## If there are two

Look at the other half of the box. Four different neighbours round a carbon make two substances, a left and [a right one][^hands].

[^hands]: ![hands]
  The same four labels on a tetrahedron and on its mirror image. Look from $A$ towards the opposite face: on one side $B$, $C$, $D$ follow each other in one sense of rotation, on the other side in the opposite one.

This does not only explain why something is missing. It says that something must be there. Lactic acid has a carbon with four different neighbours: a hydrogen, and the groups OH, CH₃ and COOH. It had puzzled the chemists. There were [two kinds of lactic acid][^lactic], one from sour milk and one from meat, with the same atoms linked in the same way. The one from meat turned the light, the other did not. Now one can say what they are. The acid from meat is one of the two hands. The acid from sour milk is a mixture of equal parts of both, and their effects cancel. There is a test for this: a mould that feeds on the mixture [eats one of the hands][^mould] and leaves the other, and then the liquid turns the light.

[^lactic]: *Read in the original:* [*Chemistry in Space*](https://archive.org/details/chemistryinspace00hoffuoft), Oxford 1891, pages 21 to 23. The words of Johannes Wislicenus, who had compared them, gave van 't Hoff the idea: if two molecules have the same structural formula, their atoms must lie differently in space. In his book van 't Hoff argues first with dichloromethane, as we did.

[^mould]: The same book, in the chapter on the separations. The mould is *Penicillium*.

:::pause
Suppose that a substance has been separated into a left and a right form. What does that say about the flat cross?
+++
It is excluded. If all places lie in a plane, together with the carbon itself, the mirror image is always the same as the thing. Nothing flat is handed. And this argument rests on something that was found.
:::

So there are two arguments, and they are not equally strong.

| what is known | what it excludes | what it rests on |
|---|---|---|
| only one dichloromethane | every shape except the regular tetrahedron | a second one that nobody has found |
| a left and a right form of one substance | everything flat | two substances that one has in one's hands |

The first is far-reaching, but it can be overturned by a single discovery. The second says less and stands more firmly. Van 't Hoff used both.

:::pause
Perhaps the carbon sits above the middle of a square of its neighbours, like the tip of a flat pyramid. Which of the two arguments excludes this?
+++
Only the first. The pyramid is not flat, and with four different neighbours it has handed forms. In fact it has too many of them: four labels can be put on in $24$ ways, and there are only $4$ turns, so there are $6$ forms, three pairs of left and right. Only one pair was known. But that is again a statement about what was not found.
:::

::drills strength

## One pair for each such carbon?

A good picture says something about cases that were not used to make it. Tartaric acid comes from wine. It has two carbons in the middle that are linked to each other. Each of them has four different neighbours: a hydrogen, the groups OH and COOH, and the other half of the molecule. The two halves are made of the same atoms, linked in the same way.

:::write tartaric short | How many tartaric acids?
Each of the two carbons can be left or right. How many different molecules are there, if the two halves are otherwise equal? How many of them turn the light?
+++ hint
Write L or R for each half. Turning the molecule round exchanges the halves.
+++ hint
What does a mirror do to L? What happens to LR in a mirror?
+++
There are four combinations, LL, LR, RL and RR. Turning the molecule round makes LR into RL, so these two are the same molecule. Three are left. The mirror exchanges L with R. So LL and RR are mirror images of each other and turn the light in opposite directions. LR becomes RL in the mirror, which is LR again. So this molecule is not handed and does not turn the light.
:::

This is what chemists had found and could not explain: a tartaric acid that turns the light to the right, another that turns it to the left, and a third that does not turn it and [cannot be separated][^meso].

[^meso]: *Reported.* Pasteur had found all of them, the last one in 1853. The "racemic acid", from which he had picked left and right crystals, is a fourth substance in the bottle but not a fourth molecule: it is a mixture of equal parts of LL and RR.

:::recall guess
This is what you concluded at the beginning.
:::

## Where this ends

:::write whole-proof proof | Six equal distances, with nothing in front of you
Four different places in space have this property: for any two of them, and any two others, there is a symmetry of the four places that takes the first two to the second two. Prove that they are the corners of a regular tetrahedron. Then show that five places in space can never have this property.
+++ hint
For five places look at any four of them. Where can the fifth be, if it has the same distance from all four?
+++
A symmetry keeps distances. So all six distances are equal, say $d$. Any three of the places are then the corners of an equilateral triangle with side $d$, and four such triangles bound a regular tetrahedron.

If five places had the property, all ten distances would be equal. Four of the places would be a regular tetrahedron with edges $d$. The fifth would have equal distances from its four corners. The points at equal distances from three corners lie on the line through the middle of the triangle, perpendicular to it, and on this line only one point is as far from the fourth corner as well. This is the middle of the tetrahedron. But its distance from the corners is $\sqrt{3/8}\,d$, which is less than $d$. So there are no five such places.
:::

So for more than four neighbours there must always be at least two forms with two equal changes. For six neighbours of a metal, the next case, the question is: [two, or three](/read/dev.chem.shapes.two-forms.green-and-violet)?

## What this rests on

| | |
|---|---|
| **Assumed** | The four neighbours of a carbon sit at definite places, and these are equal as long as the neighbours are. |
| **Follows** | One form with two equal changes forces the regular tetrahedron. Nothing flat is handed. |
| **Measured** | That there are left and right forms of lactic and of tartaric acid, and what they do to light. |
| **Not found** | A second dichloromethane. |
| **Ends where** | the four neighbours are different. Then the distances are not quite equal any more, but left and right remain. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A drawing on paper assumes more than one thinks. Ask which substances it promises that nobody has.
- "All choices give the same" is a strong condition: it makes all distances equal.
- Ask of every argument whether it rests on something found or on something missing.
- Left and right show that a molecule is not flat.
:::

## Problems

:::write halves short | Changing three
On a regular tetrahedron put the labels $A$, $A$, $B$, $C$. How many forms are there, and is one of them handed? What must happen to a pair of left and right if two of the four different neighbours are made equal?
+++
One form, and it is not handed. The mirror plane through the corners with $B$ and $C$ exchanges the two $A$, so it leaves the labels unchanged. Any other way of putting on these labels comes from this one by exchanging corners, so up to mirror images there is one form, and since it is not handed, there is only one altogether. If two of the four neighbours in a left and a right substance are made equal, both become the same substance. Van 't Hoff shows this with models of cardboard in four colours: colour the black corner white, and the two tetrahedra are the same.
:::
