---
level: inquiry
unit: orbit-counting
title: Counting orbits
stage: Third of five. Of each element, we keep only how many points it leaves alone.
question: How does one count things that a group confuses?
---
A square pane of glass fits into its frame in eight ways: as it is, turned by a quarter to the right or to the left, turned by a half, and turned over, about one of its two diagonals or about one of the two lines through the middles of its sides. Paint each corner black or white, so that one can see it from both sides. There are $2^4 = 16$ ways to do it. We call two painted panes the same if one can be put into the frame so that it looks like the other. How many different ones are there?

It cannot be $16 / 8$. The pane with four white corners, the one with four black corners and the one with a single black corner are three already. The white pane looks the same in all eight ways, so it is not one of eight. It is alone.

::marks

## Marks

@ average
Make a table with a row for each of the eight ways and a column for each of the sixteen paintings. Put a mark where the painting looks the same afterwards. Then count the marks twice.

Take the columns first, and put together the paintings that are the same pane. Such a family is called an *orbit*. If it has $m$ members, the eight ways are shared out equally among them: as many carry a painting to one member as to another. So $8/m$ of them carry it to itself, and its column has $8/m$ marks. There are $m$ such columns. So each family has eight marks, whether it is large or small. Now take the rows. They have $16$, $2$, $2$, $4$, $8$, $8$, $4$ and $4$ marks, together $48$. So there are $48 / 8 = 6$ families.

The number of families is the average of the rows: *on average, a way leaves six paintings as they are.*

@ colourings
The rows can be counted without drawing anything. A quarter turn carries a corner through all four places, so all four must have one colour, and two paintings remain. A turn about a diagonal leaves two corners where they are and exchanges the other two. That makes three colours to choose, and $2^3 = 8$ paintings. With three colours instead of two the same count gives $168 / 8 = 21$ different panes. And if one paints the six faces of a cube black or white, and turns it in its $24$ ways, one finds ten different cubes.

## The corners

@ conjugates
Wipe off the paint and look at the corners themselves. Each can be carried to each other, so they are one family, and the average is one. But the way that changes nothing leaves four corners where they are. So some other way must leave fewer than one, and that is none. The quarter turns do, for example.

Nothing here depends on glass. Whenever a finite group can carry each of several points to each other, one of its elements moves them all.

It also says something about subgroups. The ways that leave one corner in its place are two, and they form a subgroup. For another corner one gets a conjugate of it. All these subgroups together cannot contain an element that moves every corner. Here they contain three of the eight ways. The conjugates of a subgroup of a finite group, if it is not the whole group, never fill the group.

## The eight ways themselves

@ commuting
At last let the eight ways be the things that are moved. The way $g$ turns the way $x$ into $gxg^{-1}$: undo $g$, do $x$, and do $g$ again. Let $g$ turn the pane over and let $x$ be a quarter turn to the right. Then the result is a quarter turn to the left, for the turn was made with the back in front. So the two quarter turns are one family. The two diagonals are one family, and the two lines through the middles of the sides are another. With the half turn and the way that changes nothing there are five.

A mark now stands where $gxg^{-1} = x$, that is, where $gx = xg$. So the average says that $5 \cdot 8 = 40$ of the $64$ pairs commute. Choose two of the ways at random, and the chance that their order does not matter is $\frac58$. If not all pairs commute, it is never larger, in any finite group. For then the elements that commute with everything are at most a quarter of the group, so at most a quarter of the rows are full, and in the others at most half of the places have a mark: $\frac14 + \frac34 \cdot \frac12 = \frac58$.

@ classes-in-a-normal-subgroup
Now let the pane be turned, but not turned over. Four ways are left, and any two of them commute. So each is a family by itself, and the family of the two quarter turns has fallen into two. The pieces are equally large, and they had to be: the four turns are a normal subgroup, so whoever is allowed to turn the pane over can carry one piece onto the other.

## Around it

- **Before it.** When every family has the same size, one may simply divide. `fibres`
- **Beside it.** The same marks were counted twice, by rows and by columns. Many counts are proved so. `counting-means`
- **After it.** Which paintings look the same in all eight ways? If the order of the group is a power of a prime, a remainder says something about their number. `fixed-points`
- **Further up.** The number of marks in a row is the trace of a matrix, and the average of traces counts more than families. `representations`
