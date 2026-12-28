---
title: Topology
question: How does one notice a hole from inside?
subject: Mathematics
tree: topology
needs: >-
  Angles, and that those of a triangle add up to $180^\circ$. What a [continuous map](R:dev.top.limits.continuity.open-sets-only) is. In "1920" and in "What comes back" tables of four numbers and their determinant are used.
---

A small world. *Pull the dot, and walk about in it.*

Whoever leaves on the right comes in again on the left, at the same height. Whoever leaves at the top comes in at the bottom. So this world has no border and is not endless either. But has it a hole?

[[roll|Roll it up]] [[flat|Lay it flat]]

From outside one sees it at once. The right side belongs to the left one, so glue the two together, and the top to the bottom. The square becomes a tube, the tube becomes a ring, and through the middle of the ring one can put a finger.

But the finger is not in this world. Nobody who lives there has ever been in the hole. There is nothing to be found in it, not even a place. How could they know that it is there?

For two hundred years this has been asked again and again, with other means each time: by counting, by cutting, with colours, with threads, with maps, and at last inside the head of a rat. The world remained the same: *a square whose opposite sides belong together.*

## 1813: counting
@ Does it add up?

Divide the world into countries, and make a list. How many corners are there, how many edges, how many countries?

[[quads|Four sides each]] [[tris|Three]] [[hexes|Six]] [[jolt|Shake it]]

Leonhard Euler had found in 1750 that on many solids the corners, less the edges, and the sides added, always make $2$. A cube has $8-12+6$. Simon Lhuilier, a professor in Geneva, collects the solids for which this fails. One kind has an opening that goes right through, and there, he finds, the sides and the corners together are [exactly as many as the edges](http://www.numdam.org/item/AMPA_1812-1813__3__169_0/). Joseph Gergonne, who prints this, adds that he had noticed it himself long ago.

[[#sum]]On our square one can see why. Let the countries be polygons with straight sides. *Pull a corner, and the numbers stay.* There are $V$ corners, $E$ edges and $F$ countries. A polygon with $n$ sides has angles that add up to $(n-2)\cdot180^\circ$. Each edge is a side of two countries, or twice a side of the same one. So all angles together make
$$(2E-2F)\cdot180^\circ=(E-F)\cdot360^\circ .$$
But the angles stand round the corners, and round each corner they make one full turn, also where a corner lies on the side of the square. So they make $V\cdot360^\circ$. Hence $V=E-F$, and
$$V-E+F=0 .$$ {count}

On a ball the same list makes $2$, because there [the angles of a triangle are too large](/treatise/halves). So somebody who has walked through the whole land with a notebook, and gets $0$, does not live on a ball.

This asks for much patience, and one must have seen every country. Is there something that one can do instead of counting?

## 1857: cutting
@ How often can one cut before something falls out?

*Take a pair of scissors, and draw a line that comes back to its beginning.* The world is cut along it, and the picture gives every piece a colour of its own.

[[across|Once across]] [[up|Once up]] [[circle|A small circle]] [[mend|Mend it]]

The circle cuts out a piece. The line across does not. Bernhard Riemann needs surfaces for the functions of a complex number, and in the memoir [on Abelian functions](https://eudml.org/doc/147699) he tells them apart by scissors: how often can one cut until every further cut makes a piece fall out?

Cut once across, and the ring becomes a tube. It is still in one piece. Cut once up, and the tube becomes the square with which we began, and that is still one piece. The second line had to cross the first. Could one have chosen two that do not meet?

[[#two]]**No. Two closed lines on the ring that do not meet, and do not cross themselves, always divide it.** {cuts} We let them consist of finitely many straight pieces. Divide all the rest into countries with straight sides, so that both lines run along edges. Then $V-E+F=0$. Now cut. The corners and edges on the lines become double. But on a closed line there are as many corners as edges, so the sum remains $0$. Suppose that everything still hung together. The cuts have left four closed rims, two for each line. Put a new country into each rim. This gives a closed surface in one piece, with $V-E+F=4$. But for such a surface the number [is never larger than $2$](/treatise/halves).

On a ball the sum is $2$ before one cuts. So there a single closed line that does not cross itself would already lead to a $4$, if nothing fell out. *On a ball every such line cuts something off.* {ball} If it once does not, one is somewhere else.

The people there will not like to have their world cut up. But a line need not be a cut. It can also be a border.

## 1890: seven colours
@ How many colours does a map need?

Two countries that share a piece of border shall have different colours. In 1879 Alfred Kempe believed that he had proved that four colours are enough for every map on a ball. In 1890 Percy Heawood [finds the mistake](https://mathshistory.st-andrews.ac.uk/Biographies/Heawood/). What is left of the proof is good for five colours only. And in the same paper he settles the question for the ring, completely.

[[#seven]]In the picture there are seven countries. *Press one of them.* It touches all the six others, some of them across the side of the square. So here no two may have the same colour, and one needs seven. {seven}

[[#enough]]**And on the ring seven are always enough**, if the countries are polygons. {enough} At a corner at least three edges meet. (Where there are only two, the border has a bend. Leave this corner out, and $V$ and $E$ become smaller by one.) Each edge has two ends, so $3V\le2E$. Put $V=E-F$ into this, and it says $E\le3F$. Each edge has a country on both sides, so on average a country has at most six edges, and *there is one with at most six neighbours*. Erase one edge between it and a neighbour, so that the two become one country. If seven colours are enough for the new map, colour it, and draw the edge again. The neighbours of our country use at most six colours, and it takes the seventh. So from seven countries, where there is nothing to prove, one gets to eight, to nine, and to any number.

On a ball $V=E-F+2$, and in the same way $E\le3F-6$. Five countries have at most $9$ edges there. But if each of the five touches each, there are at least $10$. **So whoever finds five such countries does not live on a ball.** {five}

For the ring half a page was enough. On the ball it took another $86$ years until four colours were proved to be enough, and then a computer had to go through more than a thousand cases.

[[#wrap]]Look once more at a country and its neighbour across the side of the square. *There the map comes upon itself from behind.* That happens on a ball as well, to everybody who goes straight on. But here something is left behind that one can feel, if one has fastened a thread at home.

## 1895: threads
@ What does a way remember?

Fasten a thread at home, take the other end, and walk. Come home, and pull. Does the thread come in?

[[right|Once to the right]] [[top|Once up]] [[tight|Pull it tight]] [[reel|A new thread]]

"Geometry is the art of reasoning well from badly drawn figures," Henri Poincaré writes at the beginning of [*Analysis Situs*](https://www.maths.ed.ac.uk/~v1ranick/papers/poincare2009.pdf). But the figures must satisfy a condition: "the proportions may be grossly altered, but the relative positions of the different parts must not be upset." So a thread may be pulled about as one likes. It may not leave the world, and both ends stay at home.

[[#plane]]*Lay copies of the square side by side, without end.* In them one can follow a walk without any jump. It begins at home, and since it comes back, it ends at a copy of home, $p$ squares to the right and $q$ squares up. These two whole numbers, which may also be negative, are all that the thread remembers.

**Two closed ways from home can be pulled into each other exactly if they have the same two numbers.** {ways} If the numbers are the same, look at the plane. Both ways begin at the same place and end at the same place. Let each point of the first go in a straight line to the point that the second reaches at the same moment. All of them set out together and arrive together, and the ends do not move. And if one way is pulled into another, the end of it in the plane moves without a jump. But it can only stand at copies of home, and these lie a whole square apart. So it does not move, and the numbers stay.

[[both|First right, then up]] [[other|First up, then right]]

First right and then up, or first up and then right: these are two ways, but the numbers are the same, and one can be pulled into the other, across the square. {order} So on the ring the order does not matter. The ways, one after another, are added like pairs of numbers, and Poincaré sees that they form a *group*. On a ball [every thread comes in](/atom/top.loops.sphere), and the group has only one element. And on a ring with two holes [the order does matter](/treatise/loops).

So one thread is enough to know that this is no ball: one that does not come in. But perhaps it is only stuck, and one has not pulled long enough? The two numbers decide it. One can find them on the way: note each time that one crosses a side of the square, and in which direction.

## 1914: what is near
@ What have we never done?

We have rolled the square up, bent it, stretched it, and pulled threads about. All this left the answer as it was. But we never tore anything, and we glued only at the sides. What does it mean, not to tear?

[[#edge]]Felix Hausdorff says it [with a single word](https://en.wikipedia.org/wiki/Topological_space). For each point he lets it be given which sets are its *neighbourhoods*. *Pull the small disc over the side of the square.* It falls into two parts that lie far from each other in the picture, and still it is one neighbourhood of one point. That is all that the gluing consists of. The ring is the same set of points as the square without its right and its upper side. It has other neighbourhoods.

A map tears nothing if for each neighbourhood of the point $f(x)$ there is a neighbourhood of $x$ whose points all land in it. Two spaces are the same for topology if there is such a map from the one to the other, one to one, and the way back tears nothing either. Distances, angles and sizes do not occur in this.

[[#line]]How much depends on what is near can be seen from one line. *Walk straight on, and never turn.*

[[on|Walk on]] [[third|Rise by two thirds]] [[gold|Rise by the golden section]]

If on the way from side to side one rises by two thirds of the square, the way closes after three rounds. If one rises by a number $\alpha$ that is not a fraction, it never does. **And then it comes as near as you like to every point of the ring.** {dense} For look at the heights at which it crosses the left side, $0,\alpha,2\alpha,\dots$, without their whole parts. No two are equal. Among $n+1$ of them there are two that are at most $\frac1n$ apart, on the circle that the side is. If they are $k$ rounds apart, then every $k$ rounds bring a shift by the same small step, and such steps go round the whole circle.

Let $L$ be this line. As a line it is as simple as the number line, and near to a point is what one reaches after a short walk. But as a part of the ring other things are near to it as well: pieces of the same line on which one comes by only after a thousand rounds. In a small disc one sees infinitely many strokes. They are as many as there are whole numbers at most, so between any two of them there is a height at which no stroke lies. *So with the neighbourhoods of the ring, no small neighbourhood of a point of $L$ hangs together. On the number line there are small ones that do.* {strokes} The points are the same, and yet these are two spaces.

So a space is not its points. It is what they have to do with each other. And then the maps matter more than the points.

## 1920: a map of the world in the world
@ Must one point lie on itself?

Print a map of the ring, on rubber, and lay it on the ring. It may be stretched and turned over, and it may lie on some places several times and on others not at all, but it must not be torn. The point of the map that shows the place $x$ now lies on some place, and we call that $f(x)$. *Pull the light dot, and the dark one goes to $f(x)$.*

Luitzen Brouwer had proved ten years before that with a disc in place of the ring [there is always a point that lies on itself](/atom/top.loops.brouwer). On the ring there need not be one. Shift everything a little to the right.

[[#table]]But a map also takes threads with it. The way once to the right becomes a closed way, with the numbers $a$ and $c$, and the way once up becomes one with the numbers $b$ and $d$. If one pulls the map about, these four whole numbers cannot change a little, and so they do not change at all.

[[cat|2 1 / 1 1]] [[quarter|0 −1 / 1 0]] [[turn|0 −1 / 1 −1]] [[half|−1 0 / 0 −1]] [[wild|−2 1 / 1 −1]] [[shift|1 0 / 0 1]]

**Jakob Nielsen proves that at least**
$$\bigl|(1-a)(1-d)-bc\bigr|$$
**points lie on themselves, however one pulls.** {nielsen} *Pull at the map with the slider.* As a rule the dots come and go in pairs, but there are never fewer than this.

[[#why]]*Proof.* Lay the squares side by side again. There the map is a map $F$ of the plane, and it shifts with the squares: if $k$ is a pair of whole numbers and $A$ the table, then $F(x+k)=F(x)+Ak$. So $F(x)=Ax+p(x)$, where $p$ is the same in every square, and hence never larger than some fixed size. The place $x$ lies on itself exactly if $F(x)=x+m$ for a pair $m$ of whole numbers. Let $B$ be the table $A$ with $1$ taken from $a$ and from $d$. Then this says
$$Bx=m-p(x) .$$
If the determinant of $B$ is not $0$, one can solve for the first $x$. So we look for a point with $x=B^{-1}\bigl(m-p(x)\bigr)$. The right side never leaves a certain disc, wherever $x$ is. So on this disc Brouwer's theorem holds, and *there is a solution for every $m$*. When do two of them belong to the same place on the ring? If one passes from $x$ to $x+k$, then $m$ becomes $m+Bk$. So solutions for $m$ and $m'$ can only be the same place if $m'-m$ is one of the pairs $Bk$. And by these the pairs of whole numbers fall into [as many classes as the determinant of $B$ says](/atom/grp.abelian.index-is-determinant), without its sign. This is the number above. $\square$

If the number is $0$, one can always pull the map so that no point lies on itself. {none} So here four numbers say everything, and with [Nielsen's theorem](https://eudml.org/doc/158836) begins a theory that counts the points that a map must leave where they are.

So a ring can keep hold of a point, because it has a hole. And all this time nobody has asked what is in the hole.

## 1931: a space full of rings
@ What is in the hole?

Think of the ring as filled, like a tyre of solid rubber. What is left of space when one takes it away? Add one more point to space, infinitely far away in every direction, so that every straight line becomes a closed way through it.

[[#outside]]Then what is left is *a filled ring as well*. It stands upright and goes through the hole of the first, up to the far point, and from below back again. *Make the ring thicker, with the slider, until it becomes thin on the other side.*

One sees it best with two complex numbers $z$ and $w$ for which $|z|^2+|w|^2=1$. They make a sphere of three dimensions, and seen from one of its points this is space with one more point, as a ball seen from its pole is the plane with one more point. Where $|z|=|w|$, only the two angles are free. An angle comes back after a full turn, and so this part is our square with its two pairs of sides. On the one side of it $|z|$ is smaller. There $z$ runs through a disc and the angle of $w$ through a circle, and that is a filled ring. On the other side the two change their roles. {outside}

[[#fibres]]Now let both angles grow at the same speed. On each ring this draws the lines that go once across and once up, and on the whole they fill space with circles. No two meet, and [any two hang in each other](/atom/top.fibrations.linked) like the links of a chain. To say on which circle one is, one needs only the quotient $z/w$, a complex number or infinity, and that is a point of a ball. {fibres}

So Heinz Hopf has a map from the sphere of three dimensions to the ball. On both every thread comes in, so no thread notices anything. And still [this map cannot be pulled together to a single point](/atom/top.fibrations.hopf), because the circles hang in each other. There are ways to be caught that no thread feels.

## 2003: gluing
@ Is a space without caught threads always the ball?

[[#skin]]Take two filled rings, and glue the skin of the one to the skin of the other. That can be done in many ways. In the second ring there is a disc across the tyre, and its rim is a closed line. On the skin of the first ring it lies as a line that goes $p$ times along the ring and $q$ times round the tyre, where $p\ge1$ and $q$ have no common divisor. The rest is then determined.

[[lone|1, 0]] [[ltwo|2, 1]] [[lthree|3, 1]] [[lfive|5, 1]] [[lother|5, 2]]

What does a thread remember in the space that one gets? In the first ring alone, how often it goes along. But the line on the skin goes along $p$ times, and it is the rim of a disc. So over this disc a thread can be pulled in that goes $p$ times along. *The threads are counted like the hours on a clock with $p$ hours.* {lens} With $p=1$ no thread is caught, and it does not matter how large $q$ is: twist the first ring $q$ times, and the line lies as for $1,0$. Then it is the sphere that Hopf had filled with circles. {one}

Heinrich Tietze described these spaces in 1908. He suspected, and James Alexander showed in 1919, that $5,1$ and $5,2$ give two spaces and not one. **They are different, and neither can be deformed into the other,** {tietze} although their threads form the same group.

[[#five]]*Why?* Take Hopf's sphere of three dimensions once more, the pairs with $|z|^2+|w|^2=1$. Turn $z$ by a fifth of a full turn and $w$ by $q$ fifths, and call points one that come to each other in this way. That is [the space $5,q$](/atom/top.lens.two-rings). If $5,1$ could be deformed into $5,2$, there would be [a map of the sphere to itself](/atom/top.lens.square) that takes the turn for $5,1$ into the turn for $5,2$, done $k$ times, and that covers the sphere once, as it is or mirrored. Here $k$ is $1$, $2$, $3$ or $4$.

One map that goes with the turns can be written down: $z^k$ and $w^{2k}$, with the pair brought back to the sphere. It covers the sphere $k\cdot2k=2k^2$ times. Now deform the one map into the other so that it goes with the turns at every moment, and allow it to pass through zero. It can do so [only at five places at once](/atom/top.lens.equivariant). So the two numbers differ by a multiple of $5$. But $2k^2$ leaves $2$ or $3$ on division by $5$, and $1$ and $-1$ leave $1$ and $4$. *On the clock the hours $q\cdot k^2$ are filled, and $1$ and $-1$ have a ring.*

So the group of the threads does not always know the space.

[[#question]]But perhaps it does when no thread is caught at all? In 1904 Poincaré asks whether a closed space of three dimensions in which every thread comes in must be the sphere. It is the end of a long paper, and he adds one more sentence: "However, this question would carry us too far away."

It carried ninety-nine years far. In three texts of 2002 and 2003 Grigori Perelman [follows Richard Hamilton's idea](https://arxiv.org/abs/math/0211159): let the curvature of the space flow apart like heat, and cut where it becomes too narrow. The answer is yes. Others then [wrote the proof out in full](https://arxiv.org/abs/math/0607607), and it took them hundreds of pages.

## 2022: a ring in the head
@ How does one see the shape of a cloud of points?

A rat runs about in a box. In its brain there are cells that fire at certain places only, and for each of them these places form a grid of triangles over the whole floor. They are called grid cells, and May-Britt and Edvard Moser found them in 2005 with their group. Cells that lie near one another often have the same grid, only shifted.

Which of them fire now? That tells where the rat is within one mesh of the grid, but not in which mesh. And in a mesh the opposite sides belong together. *So it is our square, a little slanted.*

If this is right, then what the cells do, all together, should form a ring. With $149$ cells each moment is a list of $149$ numbers, a point in a space of $149$ dimensions. No one can look at that. In 2022 [Richard Gardner and others](https://www.nature.com/articles/s41586-021-04268-7) have such clouds of points, and they want to know whether they are rings.

[[#cloud]]*Pull the slider.* Join any two points that are nearer to each other than $d$, and wherever three are joined to each other, fill the triangle. With a small $d$ there is only dust. With a large one all holes are closed. In between, something shows. Each bar says from which $d$ to which other one there is a closed way that no triangles fill, and that does not come from others.

[[#bars]]Short bars are mostly chance. Two of them are long. Can one trust them? Call the distance of two points of our square the larger one of the two differences, across and up, measured the shorter way round. **If every place has a point of the cloud nearer than $e$, then for each $d$ with $2e<d\le\frac13$ both ways round the ring are caught in the net.** {bars} For go once across in very small steps, and take for each place a point of the cloud that is nearer than $e$. Two that follow each other are nearer than $d$, so they are the same or joined, and there is a closed way in the net that goes once across. In the same way there is one that goes once up. But no triangle can change the two numbers of a way. Its three sides are steps of less than a third, across and up, so together they are less than one whole round. And they lead back to the beginning, so together they are a whole number of rounds. That number is zero.

In the cells of the rat there are two long bars for ways, and one for a cavity: a ring. It is there when the rat runs about in another place, and it is there when the rat sleeps.

[[#nowhere]]The ring is not anywhere in the brain. One cannot put a finger through it. It is the way in which some cells fire together, and it has its hole all the same.

## What comes back
@ What is a hole, for those who live round it?

[[#cross]]Here is the square once more, with a yellow way that goes once across and a blue way that goes once up. *They cross a single time.*

[[yellow|Another yellow way]] [[blue|Another blue way]] [[once|These two again]]

**That is the hole.** For if two closed ways that do not cross themselves cross each other only once, neither of them divides the world, and so the world is no ball. {once} Suppose that the yellow way divided it into two sides. Whoever goes along the blue one changes sides at each crossing. After one crossing they would be on the other side, and yet back at the beginning.

So one need not count all countries, and nobody has to cut anything. Lay out two threads, and see that they cross once. It takes no look from outside, and there need not even be an outside.

[[#det]]All that was found in two hundred years can be read from these two ways. There are two of them, and $1-2+1$ is the $0$ that Lhuilier counted. Along them Riemann's scissors go. A thread is so many times the one and so many times the other. A map is known by what it makes of the two. The cloud has two long bars. And if two ways have the numbers $p,q$ and $r,s$, they cross at least
$$|ps-qr|$$
times. If they run straight, in different directions, and neither goes over its own track again, they cross exactly so often. {crossings} The reason is Nielsen's, word for word: a crossing is a moment $t$ on the one way and a moment $u$ on the other for which the two places are the same, and $(t,u)$ runs through a square with its opposite sides together.

What is the hole, then? Not a thing, and not a place. *It is a crossing that one cannot undo, however one pulls.*

## Around it
@ Where does the likeness stop?

- **Geometry.** In our square every triangle has $180^\circ$. No smooth ring in space is like that, for at its farthest point from the middle it is bent as a ball is. Topology sees no difference. {T0: But if one asks only for a tangent plane at every point that turns without jumps, there is such a ring, with ripples upon ripples, as follows from what John Nash and Nicolaas Kuiper proved in 1954 and 1955.} [One can see it.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3358891)
- **Algebra.** Each space gives a group, and each continuous map gives a map of groups. So if something is impossible for the groups, it is impossible for the spaces. But one cannot go back: the ball and a single point have the same group.
- **Numbers.** Take the complex solutions of $y^2=x^3+ax+b$, with one more at infinity, and let the right side have three different roots. Over each $x$ there are two values of $y$, but only one over the three roots and over infinity. So a list for the ball of all $x$ becomes twice as long, less four corners, and gives $2\cdot2-4=0$: the solutions form a ring. {curve} For topology all these curves are one. Which of them have infinitely many solutions in fractions, it cannot tell.
- **Dynamics.** The first of the tables above, applied again and again, [scrambles a cat and brings it back](/treatise/film). That one point stays is topology. That the cat comes back is arithmetic.
- **Physics.** In a crystal a shift by one mesh changes nothing, and so the momentum of an electron lives on a ring. In 1982 David Thouless and three others found that in thin layers, in a strong magnetic field and near absolute zero, [a certain conductance counts something on this ring](https://arxiv.org/abs/1606.06687). So it is a whole number of units, and dirt in the crystal does not change it a little.
- **Logic.** Is there a procedure that tells whether two spaces are the same? For closed surfaces it is enough [to count](/atom/top.surfaces.classification), and to see whether there is a way along which left and right are exchanged. {T0: For spaces of four dimensions there is no procedure. Andrei Markov proved it in 1958.} It rests on this, that [no procedure tells of each word in a group whether it does nothing](/atom/grp.undecidable.novikov-boone).

## The parts
@ Where does one go in?

Each part of the subject is an argument of its own. Two of them are written.

::treatises

And there are spaces whose points are functions themselves, or closed ways, or lines through zero. They too can have holes, and the same means find them.
