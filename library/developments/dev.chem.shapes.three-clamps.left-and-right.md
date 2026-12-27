---
id: dev.chem.shapes.three-clamps.left-and-right
title: What settled the octahedron?
status: draft
commission: the reading "three-clamps" of the inquiry "count-isomers" in docs/proposals/levels
checks: dev.chem.shapes.three-clamps.left-and-right/checks/
mathematics: dev.chem.shapes.three-clamps.left-and-right/mathematics.yaml
assumes:
  - {atom: chem.shapes.mirror, capability: apply}
  - {atom: chem.shapes.six-alike, capability: read}
  - {atom: chem.shapes.octahedron, capability: read}
---

Take three equal pieces of wire and bend each into a small bow. Take an apple, and mark six points on it: on top, below, in front, behind, on the left and on the right. Now stick each bow into the apple so that it joins [two neighbouring points][^try], and use every point once.

[^try]: *Try it.* Matches bent in the middle will do. Or draw the bows on an orange.

Make a second one, but at the first point where you have a choice, choose differently. Now try to turn the second apple so that it looks like the first.

:::write guess line
Can it be done, or are your two apples different for good? And would it be the same if the six points were the corners of a flat hexagon?
:::

This toy is the arrangement with which Alfred Werner, in 1912, believed that he had finished [twenty years of work][^years].

[^years]: The octahedron was [proposed in 1893](/read/dev.chem.shapes.two-forms.green-and-violet). Until then only two forms had been found where a flat arrangement would allow three. But a third one could always have been missed.

## Something that must be there

If one argues from a substance that is missing, one can always be told to look more carefully. So one should look for something that the octahedron allows and its rivals forbid. Then it is enough to *find* it.

The rivals are [the hexagon and the prism][^rivals]. What can an octahedron do that they cannot?

[^rivals]: All of them have six equal places. A hexagon and a prism allow three forms with two equal changes, and [no count of forms](/read/dev.chem.shapes.six-alike.ladenburgs-prism) without left and right tells the two apart.

The help comes from groups that hold on to the metal with both ends. The most useful one has a nitrogen at each end and two atoms of carbon between them. It is short, so we assume that it cannot join the two places that are farthest from each other. Three such clamps fill the six places, and there is nothing else round the metal. All six neighbours are nitrogen, and all three clamps are equal.

:::pause
Put the first clamp on the octahedron, between the top and the right corner. The lowest corner is still free. To which corners can it be clamped? What is then left for the third clamp?
+++
Not to the top or the right one, which are taken. The left one is not possible either: then the front and the back would be left, and they are opposite. So the lowest corner is clamped to the front or to the back, and the third clamp joins the left corner with the other of these two. There are two ways to go on.
:::

These [two ways][^clamps] are the two apples. The mirror that exchanges front and back takes one to the other. Is there also a turn that does it?

[^clamps]: ![clamps]
  Three clamps on an octahedron, and the mirror image. Each looks like a propeller with three blades, one turned to the left and the other to the right.

:::atom chem.shapes.three-clamps | Three clamps give a left and a right
Three equal clamps fill six places, and no clamp joins two places at the greatest distance from each other. On an octahedron there are two forms, which are mirror images of each other. On a hexagon and on a prism there are two forms as well, but neither of them is handed.
:::

:::atom chem.shapes.three-clamps.proof | Which symmetries leave the clamps as they are
On the octahedron there are eight ways: the top corner can be clamped to any of four, and then there are two ways to go on. The octahedron has $48$ symmetries, and they take each way to any other, so $48/8 = 6$ of them leave a given way unchanged. We can name six turns that do: the turns by a third about the axis of the propeller, and the half turns that exchange two blades. So there is no room for a reflection, and the form is handed.

A hexagon is flat, so nothing on it is handed. On the prism the farthest places are the ends of the diagonals of the side faces. So at least one clamp stands upright, because three corners above cannot be joined in pairs among themselves. The upright plane through this clamp and the axis is a mirror, and it takes the other two clamps to each other or each to itself.
:::

:::pause
What does it prove if such a substance is separated into a left and a right one?
+++
Neither the hexagon nor the prism is possible, if the clamps cannot reach the farthest places. And this conclusion needs only what has been found.
:::

::drills clamps

## The first success, and what it left open

It was not easy. How does one separate two substances that differ like a left and a right glove? They melt at the same temperature and dissolve equally well. The trick is to bring in something else that is handed. A right glove fits a right hand better than a left one. So one lets both forms make a salt with the same handed acid. The two salts are no longer mirror images, and one of them [crystallises more easily][^split].

[^split]: Pasteur had found this too, for tartaric acid. Werner first used an acid made from camphor, and for the three clamps tartaric acid itself.

In 1911 Werner and his student Victor King reported a first separation. Their substance had [two clamps, one ammonia and one chlorine][^king] round the cobalt. It was a triumph: a substance that turns the light, with the metal as the reason. Is the matter settled with it?

[^king]: *Read in the original:* [*Berichte*, volume 44](https://archive.org/details/berichtederdeuts4431deut), pages 1887 to 1898. The same was done with bromine in place of the chlorine, together with E. Scholze.

:::pause
Does this substance exclude the hexagon? Does it exclude the prism?
+++
The hexagon, yes: nothing flat is handed. The prism, no. Put the ammonia on a corner above and the chlorine at the other end of a diagonal, and clamp the two other corners above and the two other corners below. Only the identity leaves this unchanged, so it is handed too.
:::

You can prove this in the last problem below. With two different single groups the prism has enough disorder to be handed. *It is just the equality of all six neighbours that makes the case with three clamps strong.* As we said: the less there is, the less can be the reason.

## Three clamps

On 18 December 1911 the *Berichte* received the next paper. At first nothing had worked, writes Werner: the salts with the acids from camphor would not crystallise. With tartaric acid they did. [These are the angles][^angles] by which solutions of the separated salts turn yellow light.

| salt of cobalt with three clamps | one form | the other form |
|---|---|---|
| chloride | $+152°$ | $-154°$ |
| bromide | $+117°$ | $-115°$ |
| nitrate | $+132°$ | $-130°$ |

[^angles]: *Measured,* and read in the original: *Berichte*, [volume 45](https://archive.org/details/berichtederdeuts0000unse), 1912, pages 121 to 130, the table on page 124. The numbers are specific rotations. They are calculated for the same length of the way and the same amount of salt in the same volume.

:::pause
Mirror images should turn the light by exactly opposite angles. The numbers are not quite opposite. What do you make of it? How large is the error of such a measurement?
+++
The two forms were separated and measured one after the other, so the difference in each line shows how exact the work was: about $2$ degrees in $130$, less than two in a hundred. A little of the wrong form left in the crystals already makes a number smaller. With this error the angles are opposite in all three lines. The chloride and the bromide differ much more from each other than left from right, partly because the same weight contains different numbers of cobalt atoms.
:::

::drills angles

Werner writes that this is the furthest consequence that can be drawn from the octahedron, and that it brings [the proof to its end][^end].

[^end]: "den Abschluß der schwierigen Beweisführung für das Oktaeder-Schema", page 122. He adds that it would have counted even if the two forms had not turned the light, because what matters is that both exist.

## Is it really the end?

Let us check it as strictly as the others.

*It excludes what is flat,* whatever the clamps may do. For this one needs nothing but the two forms.

*It excludes the prism,* if a clamp cannot reach along a diagonal of a side face. This is an assumption about the length of a chain with two carbons, and it had good reasons. If the clamps lay along the three diagonals, the prism would be handed as well.

*It does not exclude the stretched octahedron.* Pull the octahedron apart at two opposite faces. The three clamps still make a left and a right propeller. Here the old argument has to help: a stretched octahedron allows three forms with two equal changes, and only two have been found.

So the two arguments complete each other. The found pair excludes the hexagon and the prism. For the exact shape one still needs the third form that was never seen. The word "proof" was a little too large. But it is hard to find a better argument that uses only bottles and light.

:::write judge short | Your judgement
Which would convince you more: twelve kinds of salts in which a third form was never found, or one substance separated into left and right? Say for each what a sceptic could still answer.
:::

Later one could look. X-rays show six nitrogens round the cobalt, and in 1955 Japanese crystallographers [determined with X-rays][^saito] which of the two salts is the left propeller and which the right one. No count can tell this.

[^saito]: *Reported.* Saito, Nakatsu, Shiro and Kuroya, [*Acta Crystallographica*, 1955](https://doi.org/10.1107/s0365110x55002211). We have not read the paper.

And the prism exists here too. In 1965 a compound of the metal rhenium [was described][^rhenium] in which three clamps hold on with sulphur, and the six places are the corners of a prism. So "six neighbours sit at the corners of an octahedron" is not a law of nature. It was right for the metals that Werner looked at, because he looked.

[^rhenium]: *Reported:* Eisenberg and Ibers, [*Trigonal Prismatic Coordination*](https://doi.org/10.1021/ja01094a046), 1965. We have not read the paper.

:::recall guess
This was your guess about the apples.
:::

## Where this ends

:::write whole-proof proof | Two propellers, with nothing in front of you
On the six corners of a regular octahedron put three equal clamps, each between two neighbouring corners, so that every corner is used. Prove that such a form cannot be turned so that it covers its mirror image.
+++ hint
How many ways to put on the clamps are there? How many of the $48$ symmetries leave one of them unchanged?
+++ hint
It is enough to find six turns that leave the clamps as they are.
+++
Call the corners $\pm x$, $\pm y$, $\pm z$. The corner $+x$ is clamped to one of the four corners $\pm y$, $\pm z$. If it is $+y$, then $-x$ cannot be clamped to $-y$, because the opposite corners $\pm z$ would be left. So $-x$ is clamped to $+z$ or to $-z$, and $-y$ to the other. There are $4\cdot2 = 8$ ways.

The symmetries can take $+x$ and $+y$ to any two neighbouring corners in a given order, and the reflection that exchanges $+z$ with $-z$ exchanges the two ways that are left. So each way can be taken to each other one, and exactly $48/8 = 6$ symmetries leave a given way unchanged.

Take the clamps $\{+x,+y\}$, $\{-x,+z\}$, $\{-y,-z\}$. The map with $x\mapsto z$, $y\mapsto-x$, $z\mapsto-y$ has the determinant $1$ and takes the first clamp to the second, the second to the third, the third to the first. The map with $x\mapsto y$, $y\mapsto x$, $z\mapsto-z$ has the determinant $1$ too, takes the first clamp to itself and exchanges the others. From these two one gets six turns, one for each order of the clamps. So all symmetries that leave the clamps unchanged are turns.

If a turn $t$ took the mirror image $m$ of the form back to the form, the reflection followed by $t$ would leave the clamps unchanged. It is not a turn, so this is impossible.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | A clamp is too short for the farthest places. The clamps are equal and not handed themselves. |
| **Follows** | On an octahedron three clamps are handed, on a hexagon and on a prism they are not. |
| **Measured** | Two forms that turn the light by opposite angles. |
| **Not found** | A third form with two equal changes. Only this speaks against the stretched octahedron. |
| **Ends where** | the metal prefers another shape. Rhenium with sulphur sits in a prism. |

## What to take with you

:::pause
What would you take with you from all the bottles? Say it to yourself in a few words, and then compare.
+++
- Counting forms says which shapes are possible. It does not see distances or angles.
- Look for something that one picture promises and all its rivals forbid. Then a single find decides.
- Make the case as poor as possible. With six equal neighbours nothing but the arrangement can be the reason.
- To show that a thing is handed, count the symmetries that leave it unchanged, and name as many turns.
- After "it is proved" ask which rivals were on the list, and which was forgotten.
:::

## Problems

::problem x.chem.shapes.two-clamps
