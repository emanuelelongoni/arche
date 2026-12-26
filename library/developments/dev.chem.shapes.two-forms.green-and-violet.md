---
id: dev.chem.shapes.two-forms.green-and-violet
title: How do six neighbours sit round a metal?
status: draft
commission: the reading "six-round-a-metal" of the inquiry "count-isomers" in docs/proposals/levels
checks: dev.chem.shapes.two-forms.green-and-violet/checks/
mathematics: dev.chem.shapes.two-forms.green-and-violet/mathematics.yaml
assumes:
  - {atom: chem.shapes.six-alike, capability: read}
---

A salt of cobalt lies in a dish, and it is green. In the dish beside it lies another one, and it is violet. Both are made of the same parts in the same numbers. In both, an atom of cobalt is surrounded by six neighbours: two are chlorine, and four are [nitrogen, held in pairs by a short chain][^salts].

[^salts]: *Read in the original:* Alfred Werner, [*Beitrag zur Konstitution anorganischer Verbindungen*](https://archive.org/details/sim_zeitschrift-fuer-anorganische-und-allgemeine-chemie_1893_3), 1893, pages 297 to 299. The salts had been made by Sophus Mads Jørgensen. The chain is ethylenediamine. We come back to it.

Something in the arrangement must be different. In 1893 Alfred Werner, twenty-six years old, proposed how to see it. Put the metal in the middle, and let the six neighbours sit at the corners of an octahedron, he wrote. This is the simplest. Then he asked what follows, and whether the facts support it.

:::write guess line
An octahedron is made of two square pyramids put together at the base. It has six corners. Change two of them in the same way: how many different forms do you expect?
:::

## Two forms

In an octahedron every corner has one corner opposite to it, on the other side of the middle. The four others are its neighbours, all in the same position towards it.

:::pause
Change two corners equally. How many forms are there? And with three equal changes?
+++
With two there are two forms: the changed corners [are neighbours or opposite][^octahedra]. With three there are two as well: either two of them are opposite, or no two are, and then they are the corners of one face.
:::

[^octahedra]: ![octahedra]
  Neighbours and opposite. The small point is the metal.

:::atom chem.shapes.octahedron | Two equal changes on an octahedron
With two equal changes the corners of a regular octahedron allow two forms, and with three equal changes also two. None of them is handed.
:::

Two forms, a green and a violet one. If the six neighbours were in a plane, at the corners of a hexagon, there would be three, just as in [benzene][^benzene]. If they were at the corners of a prism, there would be three as well.

[^benzene]: The [three bottles](/read/dev.chem.shapes.third-change.three-bottles) held the three pairs. That the prism gives the [same numbers](/read/dev.chem.shapes.six-alike.ladenburgs-prism) was shown by Ladenburg.

In his book of 1911 Werner puts it in this way: with a flat formula one ought to get the same number of products as with benzene, that is, three. But ["up to the present, and in spite of much careful work, it has been found impossible to obtain three isomers. More than two have never been obtained."][^book]

[^book]: *Read in the original:* [*New Ideas on Inorganic Chemistry*](https://archive.org/details/newideasoninorga00wern), London 1911, page 253.

::drills counts

## What exactly two would prove

How good is this argument? Let us first be generous. Suppose we *knew* that there are exactly two forms and never a third. Would the octahedron then be certain? There are many ways to put six points in space.

:::atom chem.shapes.two-forms | Exactly two forms make an octahedron
Let six places in space be equal: each can be taken to every other by a symmetry. Suppose that with two equal changes there are exactly two forms, mirror images counted as the same. Then the places are the corners of a regular octahedron.
:::

So it would be certain. Werner looked at one shape that fits. There is no other. The proof is a small piece of detective work, and we do it in three steps.

*First.* The fifteen pairs of places fall into two kinds. Join two places by a line if their pair is of the first kind. All places are equal, so each has the same number of lines. Each place has five others, so the lines and the missing lines together are five at each place. One of the two numbers is therefore $1$ or $2$. We draw the kind with the fewer lines.

:::pause
Six points, and each has exactly two lines. What can the drawing look like? And with one line at each point?
+++
With two lines at each point one can walk along the lines and always comes back. So there are closed rings with at least three points each: one ring of six, or two triangles. With one line at each point there are three separate pairs. These are [all possible drawings][^nets].
:::

[^nets]: ![nets]
  The three networks on six points. They say who is joined to whom, and nothing yet about the places in space.

*Second.* Two of the drawings are impossible. In a ring of six the pairs that are not joined are of two kinds: with one place between them, or opposite. No symmetry of the ring takes one to the other. That would make three kinds altogether, and we have only two.

:::write triangles short | Two triangles
Why can the drawing not be two triangles? Remember that all pairs of one kind have the same distance.
+++ hint
Take one corner of the second triangle. What do you know about its distances from the corners of the first?
+++
The three corners of the first triangle have equal distances from each other. A corner of the second triangle has equal distances from all three of them, so it lies on the line that stands perpendicular on the first triangle in its middle. This holds for all three corners of the second triangle. But then they lie on one line, and they do not make a triangle with equal sides.
:::

*Third.* So there are three separate pairs, all equally long, and all other distances are equal. Let $A$ and $A'$ be one pair. Every other place is as far from $A$ as from $A'$. So the four others lie in one plane, which stands perpendicular on the line $AA'$ in its middle. The same is true for each of the three pairs. Three lines that are perpendicular to each other, cross in their middles and are equally long: their ends are the corners of an octahedron.

This is a surprising theorem. From *two* one can read off the whole shape, and from *three* one cannot: the hexagon and the prism both give three.

::drills forced

## But were there only two?

Now we are strict again. In the dishes there are two salts. Exactly two, or at least two?

:::pause no
Two forms have been found, and the places are equal. Is the hexagon excluded now?
+++
No. A hexagon allows three forms, and it would be no wonder if one of them had not been made. The same is true for the prism. The two dishes alone exclude nothing. Everything depends on the third dish, which is not there.
:::

It is worth looking at how such a gap can arise. Werner's theory says that there should be a green and a violet salt also when the four other neighbours are simply four molecules of ammonia. In 1893 he wrote that this salt *must* occur in two forms. But at that time only the green one was known. The violet ones all had the short chains, and some thought that [the chains were the reason][^chains]. The green salt with ammonia had been described in 1856. The violet one was made by Werner [in 1907][^late].

[^chains]: *Read in the original,* pages 255 and 256 of the book of 1911.

[^late]: Page 258 of the same book gives the sources: Gibbs and Genth, 1856, for the green salts, and Werner's own paper of 1907 for the violet ones.

:::write fifty short | Fifty years with one form
Imagine a chemist in the year 1900 who knows only the green salt with ammonia. They say: "There is only one form. So any two of the six places are in the same position to each other." Show that this cannot be true for any shape at all. What should they have concluded?
+++ hint
What would the distances between the six places be?
+++
If any two places could be taken to any other two, all fifteen distances would be equal. But in space there are at most four points with equal distances from each other. So whatever the shape is, there are at least two forms with two equal changes. The chemist should have concluded that at least one more substance is waiting to be made.
:::

So a second form had been missing for half a century, although mathematics can say that it had to be possible. Why should not a third be missing now? Werner himself did not take the proof for finished. He went on to look for something that the octahedron promises and the others do not. Until then the argument rested on [many cases][^promise] in which nothing was found.

[^promise]: By 1911 Werner lists twelve kinds of cobalt salts with two forms, and others of chromium and platinum. In none of them had a third been found.

## Which is which?

There are two forms and two dishes. Is the green one the form with the chlorines opposite, or the violet one? Counting a third change could help again, but Werner had something simpler: a clamp.

Some groups take two of the six places at once, because they hold on to the metal at both ends. They are short. A carbonate, for instance, has only one atom of carbon between the two oxygens that hold on. It cannot reach to the opposite side of the metal.

:::pause
Starting from such a clamped substance one takes the clamp away and puts two single groups in the two places. Which form comes out, if the groups take the places that have become free?
+++
The one with the two groups at neighbouring places, because the clamp could join only neighbours.
:::

In this way he found that the violet salts have [their chlorines at neighbouring places][^violet]. So in the green ones they are opposite.

[^violet]: *Read in the original,* pages 257 and 258. With ammonia the violet salt comes from a substance in which two groups OH form a bridge between two atoms of cobalt. That the new groups take the free places is an assumption. Werner checked that different ways lead to the same result.

:::recall guess
This was your guess.
:::

## Where this ends

:::write whole-proof proof | From two to eight faces, with nothing in front of you
Six places in space are equal, and with two equal changes there are exactly two forms, mirror images counted as the same. Prove that the places are the corners of a regular octahedron.
+++ hint
Join the pairs of the rarer kind. How many lines does each place have?
+++ hint
All pairs of one kind have the same distance.
+++
The pairs fall into two kinds, and a symmetry keeps the distance, so in each kind all distances are equal. Since the places are equal, each lies in the same number of pairs of the first kind and in the same number of the second, together five. One of the numbers is $1$ or $2$. Join the pairs of this kind.

With two lines at each place there would be a ring of six or two triangles. In a ring of six the symmetries keep the lines, so they keep the distance along the ring, and the pairs that are not joined are of two kinds. That makes three. With two triangles each corner of one has equal distances from the corners of the other, and so the three corners of the one lie on the perpendicular line through the middle of the other. But they are the corners of an equilateral triangle and do not lie on a line.

So there is one line at each place, and we have three pairs $AA'$, $BB'$, $CC'$ of equal length. All other distances are equal. So $B$, $B'$, $C$, $C'$ lie in the plane through the middle of $AA'$ perpendicular to it, and correspondingly for the others. The three lines are perpendicular to each other. The three planes meet in one point $O$. The line $AA'$ lies in the planes that belong to $BB'$ and $CC'$, so $O$ is on it, and since $O$ is in the plane of $AA'$, it is the middle. The same holds for the other two pairs. So the places are the ends of three equal axes that cross at right angles in their middles.
:::

What the octahedron promises and the hexagon does not is, once more, [a left and a right](/read/dev.chem.shapes.three-clamps.left-and-right).

## What this rests on

| | |
|---|---|
| **Assumed** | The six neighbours sit at definite places in the first shell of the metal, and the places are equal. |
| **Follows** | If there are exactly two forms with two equal changes, the shape is the octahedron. There can never be only one. |
| **Found** | Two forms, in many cases. The violet ones come from clamped substances. |
| **Not found** | A third form. |
| **Ends where** | a metal has four neighbours or eight, or the places change so quickly that forms cannot be separated. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask two questions separately: what would follow if the number were exact, and how do we know that it is?
- Sort pairs into kinds and draw the rarer kind. Few lines leave few drawings.
- Equal distances are hard to have: four points at most in space.
- A theory that says "this must exist" can be tested by making it.
:::

## Problems

:::write planes short | The stretched octahedron
Lift three corners of a hexagon by turns and lower the three others, but not so far that a regular octahedron is made. How many forms with two equal changes are there, with mirror images counted as the same? Why does this agree with the theorem?
+++
Three. The neighbours in the hexagon, the places with one between them, and the opposite places have three different distances. So there are at least three kinds, and the twelve symmetries make exactly these three. The theorem says that two kinds occur only in the regular octahedron, where the first two distances have become equal.
:::
