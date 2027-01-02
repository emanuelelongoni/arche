title: Two names for one place
question: How is a new space made from old ones?
design: gluing-spaces
needs: continuous functions of one and two variables, closed and bounded sets, angles; Euler's number of corners, edges and faces is met on the way
colour: #9c2f00
form: chapters

# The paper ring
@ What do the ends of a strip know?

Take a long strip of paper, bend it, and glue its ends together. You have a ring. Take a second strip, give one end half a twist first, and glue. This is another thing. A pencil line along its middle comes back to where it began only after it has been on both sides of the paper. The band has *one* side. It is named after August Ferdinand Möbius, who described it in 1858, and Johann Benedict Listing did so in the same year.

Now take scissors, and cut the twisted band along its middle, all the way round. How many pieces will fall on the table?

:::try guess
Say it before you cut. And what if one cuts not along the middle but nearer to one edge, and goes on until the scissors come back to where they began?
+++ A hint
It is hard to see in the twisted paper. Lay the strip flat again, before it is glued. Where does a cut go on when it arrives at the right end?
+++ Ours
Cut along the middle, and there is *one* piece, twice as long and half as wide. Cut nearer to an edge, and there are *two*, linked in one another: a band of the old length and a band that is twice as long.

The flat strip shows why. Give each point its height between $0$ and $1$. With half a twist the height $h$ at the right end is glued to the height $1 - h$ at the left end. A cut at $h = \frac12$ meets itself after one round. The part above it, with the heights from $\frac12$ to $1$, goes on in the part below. So both are one piece.

A cut at $h = \frac13$ goes on at the height $\frac23$, and only after the second round is it back. The part between $\frac13$ and $\frac23$ goes on in itself. The part below $\frac13$ goes on above $\frac23$, and there again below. That is one more piece, and it takes two rounds.
:::

:::piece strip
:::

*Cut at any height, and read the plan below the band.* One does not need the twisted band to know what the scissors do. One needs a flat strip and a list: which place at the right end is the same as which place at the left end.

Let us follow this thought. A place at the seam of the ring lies on the strip twice, once at the left end and once at the right. It has two names. The strip is a list of names, and the glue says which names mean one place.

:::try edge
How many edges has a band with $n$ half twists? For which $n$ has it only one side? Answer from the plan, and ask what the plan does not know.
+++ A hint
All that counts is how the ends are glued. How many ways are there?
+++ Ours
If $n$ is even, then height $h$ is glued to height $h$. The upper edge closes with itself, and so does the lower one. There are two edges and two sides. If $n$ is odd, then $h$ is glued to $1 - h$, the upper edge goes on in the lower one, and there is one edge and one side.

So the plan has only two cases. A band with two half twists has the same plan as the plain ring, and yet one cannot bend one into the other without scissors, for its two edges are linked. The plan knows how the band hangs together. It does not know how the band lies in space. For somebody who lives *in* the paper there is no difference.
:::

:::answer 0
Rings, bands, balls, tables: some spaces are made from others. A first answer, however rough. **How is a new space made from old ones?**
:::

## A room without walls

Many old computer games are played on a square screen without walls. Whoever leaves on the right comes in on the left, at the same height. Whoever leaves at the top comes in at the bottom. Nobody has glued anything, and still the player moves in a space without an edge.

:::piece screen
:::

*Pull the flag over an edge, and then over a corner. Then change the rule.* With the first rule the flag always comes back as it was. With the second it may come back as its own mirror image. The ink on the paper has not changed its shape. The flag has walked along a twisted band.

:::try torus
Glue the first square with real, elastic paper. What do you get? And what happens with the second rule, where the right and the left edge are glued with a twist?
+++ A hint
Glue one pair of edges first. The two edges that are left have become circles.
+++ Ours
Top to bottom gives a tube. Its ends are two circles, and to glue them at equal heights one bends the tube round until they meet. The result is the surface of a ring, a *torus*.

With the second rule the two end circles run in opposite directions. In space one end has to come at the other from within, and for that the tube would have to go through its own wall. The surface has no edge, and one cannot make it out of paper without a cut. It is called the *Klein bottle*. As a space for a game it is as good as the first one. The player notices no wall that is cut.
:::

So a gluing makes sense, even if no paper can do it. All one needs is the list of names, and the rule which names agree. But if one cannot look at the result, what does it mean to know it?

# What the glue does
@ When are two gluings the same space?

Let us be careful for once, with the simplest gluing of all. The interval from $0$ to $1$ is a thread, and the names $0$ and $1$ are to mean one place. We say that the result is a circle. But what is there to be said?

Here is a gluing that goes wrong. The name $1$ is superfluous, one might think, since its place has the name $0$ already. So leave it out, and take the names $0 \le t < 1$, each for one place. Then nothing is glued. A thread is left whose upper end is missing, and it is no circle.

Both times each place of the circle has a name. The difference is in what is *near*. On the circle, the places with the names $0.9$, $0.99$, $0.999$ come nearer and nearer to the place $0$. The second list does not say so. The first one does, because these names come nearer to $1$, and $1$ is another name for $0$.

## Ask the maps

How can one say this once for all gluings? Think of a thermometer that is carried round the circle. At each place it shows a temperature, and the temperature does not jump. On the thread this is a continuous function $f(t)$ from $0$ to $1$ with $f(0) = f(1)$. Nothing else is needed, and nothing less will do.

:::law What a glued space is
Let $K$ be a set of names, and let a rule say which names mean the same place. A map from the glued space is *continuous* if it is continuous when read on the names. So a continuous map from the glued space is the same as a continuous map from $K$ that gives the same value to names of the same place.
:::

So one can work with a glued space through the maps *out of* it, and never has to look at it. Such a map may go to the numbers, to a plane, or to any other space with distances. We call two spaces the *same* if their places correspond one to one, and if under this correspondence the continuous maps out of the one are exactly the continuous maps out of the other.

The circle in the plane should be the same as the glued thread. The map $t \mapsto (\cos 2\pi t, \sin 2\pi t)$ gives the same point for $0$ and $1$ and otherwise different points. But this is true of the bad list as well. Something else has to be used, and it is that the good list has its ends.

:::law How to recognise a glued space
Let $K$ be a closed and bounded set in a plane or a space of any dimension, and let $f$ be a continuous map from $K$ to such a space. Glue two names exactly if $f$ gives them the same point. Then the glued space is the same as the image $f(K)$.
:::

:::try recognise
Prove it. The points of $f(K)$ correspond to the glued places, one to one. So let $h$ be a map defined on $f(K)$. Read on the names it is $x \mapsto h(f(x))$. What is to be shown is that $h$ is continuous on $f(K)$ exactly if this is continuous on $K$.
+++ A hint
One direction is easy. For the other, suppose that points $y_1, y_2, \dots$ of $f(K)$ converge to the point $y$ of $f(K)$, but the values $h(y_n)$ do not converge to $h(y)$. Choose names.
+++ Another hint
A sequence in a closed and bounded set has a part that converges to a point of the set.
+++ Ours
If $h$ is continuous, then so is $h(f(x))$, one map after the other.

Now let $h(f(x))$ be continuous on $K$. Suppose that $y_n \to y$ in $f(K)$, but $h(y_n)$ does not converge to $h(y)$. By leaving out members we may assume that all $h(y_n)$ keep some distance from $h(y)$. Choose names $x_n$ with $f(x_n) = y_n$. As $K$ is closed and bounded, some of the $x_n$ converge to a point $x$ of $K$. Along these $f(x_n) \to f(x)$, and $f(x_n) = y_n \to y$, so $f(x) = y$. As $h$ read on the names is continuous, $h(y_n) = h(f(x_n))$ converges to $h(f(x)) = h(y)$ along these $n$. But they keep their distance. This is a contradiction.
:::

For the bad list the names $0.9, 0.99, 0.999, \dots$ have no limit in the list, and the proof stops there.

:::try ball
Take a round disc and glue all points of its rim to a single place, as one closes a purse with a cord. Take two discs and glue them along their rims. Show that both times one gets the surface of a ball.
+++ A hint
You need not glue anything. It is enough to find a map $f$ to the surface of the ball that agrees exactly for the right names.
+++ Ours
*Two discs.* Lay them flat on top of one another in the plane of the equator. Move each point of the first straight up until it meets the ball, and each point of the second straight down. Two names go to the same point exactly if they are the same point of the rim. Two discs side by side are closed and bounded.

*One disc.* Let the centre go to the south pole. Send the point in the direction $\varphi$ at the distance $r$ from the centre to the point of the ball with the longitude $\varphi$ that is $r \cdot 180°$ away from the south pole. For $r = 1$ all directions arrive at the north pole, and otherwise different points stay different. This is continuous.
:::

The purse and the two discs are quite different lists, and they describe one space. So a map from the ball can be given in two ways, and one takes the one that suits. That is the use of having many names.

:::read R:dev.top.built.quotient-map.the-superfluous-point | How are points glued?
There the agreement is made with open sets, for spaces that lie in no plane and have no distances.
:::

# Two notes
@ Where do all pairs live?

Until now somebody gave us the glue. Often it is there before anyone thinks of gluing.

Play two notes together, and ask only which notes they are. Then it makes no difference in which order you name them: C and G are the same chord as G and C. Musicians also call two notes by the same name if they are one or more octaves apart. Raise a note slowly, and after an octave it has its old name again. So the notes form a circle, and we count one round as $1$. A chord is a pair of points on this circle, without an order, and the two may be equal.

All these chords together form a space. Two chords are near if their notes are near. What does this space look like?

:::piece chords
:::

*Move the two notes.* Follow the dot in the plan. It leaves on the right, and it comes in on the left, upside down.

:::try chordspace
Take the way from the first note to the second, upwards in pitch. Let $d$ be its length, between $0$ and $1$, and let $m$ be the point in the middle of the way. So the pair $(m, d)$ is a name for a chord. Which names belong to the same chord? What space is it?
+++ A hint
Exchange the two notes. Now the way goes round the other side of the circle. What are its length and its middle?
+++ Another hint
If $m$ runs over the whole circle, every chord has two names. What if $m$ runs only over half a round?
+++ Ours
The two ways together make a full round. So the other way has the length $1 - d$, and its middle is just opposite to $m$. Hence
$$(m, d) \quad\text{and}\quad \left(m + \tfrac12,\ 1 - d\right)$$
are names of the same chord, and there are no others.

So it is enough to let $m$ run from $0$ to $\frac12$. Each chord has one name there, except at the ends: the name $(\frac12, d)$ means the same as $(1, 1-d)$, and that is $(0, 1 - d)$, as $m = 1$ is $m = 0$. So we have a strip, and at its ends the height $d$ is glued to the height $1 - d$. *All chords of two notes form a Möbius band.*
:::

Nobody has twisted anything. The twist is in the words “without an order”. The edge of the band consists of the chords with $d = 0$ or $d = 1$, two equal notes. It is one closed line, and to walk round it once is to raise a double note by a whole octave. The middle line, $d = \frac12$, consists of the chords of two opposite notes. A musician calls them *tritones*. This line is closed after half an octave already, because C with F sharp has become F sharp with C.

Dmitri Tymoczko described such spaces in 2006, for chords with any number of notes. In them the way from one chord to the next is a path, and voices that move little make a short one.

## The middle of two winds

On a line two points have a middle, and it changes continuously if they do. Two winds blow from different directions. Is there an average direction?

:::try mean
One asks for a rule that gives to any two directions $x$ and $y$ a direction $M(x, y)$, without jumps, such that $M(x, y) = M(y, x)$ and $M(x, x) = x$. Show that there is none. (A direction is a point of a circle.)
+++ A hint
The rule is a map from a Möbius band to the circle. What does it do on the edge?
+++ Another hint
While a chord walks along a closed path in the band, its value under $M$ goes round the circle a whole number of times. This number cannot change if one shifts the path a little. Which path becomes the middle line if one pushes the edge towards it? How often does it run along the middle line?
+++ Ours
Let the pair $\{t, t\}$ run with $t$ from $0$ to $1$. Its value is $t$, so it goes round the circle exactly once.

Now let $\{t, t + s\}$ run in the same way, with a fixed $s$, and let $s$ grow from $0$ to $\frac12$. For each $s$ the path is closed, so the value goes round a whole number of times. This number changes nowhere, since a whole number that depends on $s$ without jumps is always the same. So for $s = \frac12$ it is still $1$.

But the pair $\{t, t + \frac12\}$ is back already at $t = \frac12$, and then it does the same again. So the value goes round an *even* number of times. And $1$ is not even.
:::

Take $x$ and $y$ nearly equal and the middle is clear. Take them opposite and there are two middles, with no reason to prefer one. One might have hoped to make a clever choice there and to smooth it out. The band forbids it. And this is not about winds only: *no* rule for averages on a circle can treat its two numbers alike and never jump.

:::answer 1
You have now met a space that nobody has glued, and that was glued all the same. **How is a new space made from old ones?** What has to be given, and what does one do with it?
:::

# Four points on a curve
@ What can a band do that paper cannot?

Draw a closed curve that does not cross itself, as wild as you like. Are there four points on it that are the corners of a rectangle?

For a circle there are many. For a coastline it is far from clear. One would try to move four points until they fit, and four points on a line that nobody knows are hard to steer. Herbert Vaughan found a proof about 1977 that steers nothing at all.

:::piece rectangle
:::

*Pull the curve into any shape, and look for the gold.* On the right stands the surface that Vaughan thought of. Here is how it is made.

:::try diagonals
How does one recognise a rectangle by its two diagonals? Use only the middle of each and its length. Then turn the question about four points into a question about pairs.
+++ Ours
Four points form a rectangle exactly if the two diagonals have the same middle and the same length. For two diagonals with the same middle belong to a parallelogram, and only in a rectangle are the diagonals of a parallelogram equally long.

So we look for *two different pairs of points on the curve with the same middle and the same distance*. Two such pairs have no point in common, for a point and the middle determine the other point. And the distance is not $0$, since from the distance $0$ and the middle the pair is known. So they are four different points.
:::

For each pair of points $p$, $q$ of the curve set up a point in space: above the middle of $p$ and $q$, at a height equal to their distance. The pair has no order, for middle and distance do not ask for one. If $p = q$, the point lies on the curve itself, at height $0$, and otherwise it lies above the paper.

A closed curve is a circle, as far as its points are concerned. So all its pairs form a Möbius band. We have laid this band into space. *Its edge lies on the curve, and all the rest is above the paper.* If there is no rectangle, then no two pairs land on the same point, and the band does not cross itself.

Is that possible? The edge of the paper band winds through space. Here the whole edge would have to lie flat on the table, and the band would have to stand over it like a tent.

:::try mirror
Suppose that the band does not cross itself. Put a mirror on the table. The band and its image together form a surface in space. Show that it has no edge, does not cross itself, and that somebody who walks on it can come back mirrored.
+++ A hint
Where do the band and its image meet?
+++ Ours
The band meets the plane of the table only in its edge, and the image does so in the same points. So the two meet exactly along the edge, and there each point of the edge of the one is glued to the same point of the other. No edge is left. Neither part crosses itself, and one is above the table and the other below. And in the upper half alone one can walk once along the middle of the band and come back mirrored.
:::

So two Möbius bands have been glued along their edges. The result has no edge, and it has one side only. Now we have to see that there is no room for such a thing in space.

:::try sides
Let a surface in space consist of finitely many flat triangles. Along each edge exactly two of them meet, and otherwise they do not cross. Show that such a surface has an inside and an outside. So it cannot have only one side.
+++ A hint
How does one see whether a point is inside a closed line in the plane? Shoot a ray and count.
+++ Another hint
Choose a direction that is parallel to none of the triangles. Let the point move a little, without touching the surface. When does the number of hits change, and by how much?
+++ Ours
Choose a direction that is parallel to no triangle. From each point that is not on the surface shoot a ray in this direction, and ask whether it hits the surface an even or an odd number of times. (If the ray meets an edge, move the point a very little.)

Let the point move without touching the surface. The number of hits changes only when the ray passes over an edge. There two triangles meet. If they lie on both sides of the ray, one hit is replaced by another. If they lie on the same side, two hits come or go. So *even* stays even, and *odd* stays odd. (A path can avoid the moments at which the ray passes over a corner.)

But if the point goes through the surface in the middle of a triangle, then one hit is added or lost. So on the two sides of a triangle one point is odd and the other is even.

Now walk on the surface along a closed path, and hold a short needle upright on it. Its tip never touches the surface. So it is always odd or always even, and at the end it stands on the side on which it began. The surface has two sides. And whoever stays on one side and knows a left and a right hand does not come back mirrored.
:::

The surface over a curve is bent, and it may be as wild as the curve, so counting hits is not yet enough for it. But the answer is the same. “Around nothing” proves in its sixth chapter that a twisted band with its edge on a table and the rest above it must cross itself, however wild it is. So two pairs share a mark.

:::law Vaughan's theorem
On every closed curve in the plane that does not cross itself there are four points that are the corners of a rectangle.
:::

Look at what has happened. The question was about points on a line in the plane. The pairs of points were a list. The list had two names for each thing, so it was glued, and the glue had a twist, and the twist does not fit into space. The proof does not say where the four points are. It says that they are there.

:::try degenerate
What does the proof say about a figure eight, a curve that crosses itself once? And where would it break down if one took pairs *with* an order?
+++ A hint
For a figure eight two different names on the circle mean the same point of the curve. Is that a rectangle?
+++ Ours
In a figure eight the crossing point $c$ has two names, $s$ and $t$. For any other point $q$ the pairs $\{s, q\}$ and $\{t, q\}$ have the same middle and the same distance. So the band crosses itself for a silly reason, and the proof says nothing. (A figure eight may have rectangles all the same.)

With an order the pairs form a torus, and $(p, q)$ and $(q, p)$ always land on the same point. So again the surface meets itself everywhere, and nothing follows. The proof works because all names of one pair were glued beforehand.
:::

# Everything from one polygon
@ Which surfaces can one glue?

A square with one rule was a torus, and with another a Klein bottle. Now take a polygon with six sides, or with a hundred, and glue the sides in pairs, in any way. Which surfaces come out? There are a great many ways. Does each make a new surface?

Let us write a gluing as a word. Walk once round the polygon, and write a letter for each side. The two sides that are glued get the same letter. Give each letter a direction. If you walk along a side against its direction, write $a^{-1}$. So the torus is $a\,b\,a^{-1}b^{-1}$, and the Klein bottle is $a\,b\,a^{-1}b$. The word $a\,a$ belongs to a disc whose rim is glued to itself, each point to the one opposite.

A word is only one plan of its surface. *Cut the polygon in two, along a line from corner to corner, and glue the two parts together along another letter.* The surface is the same, for the cut is glued again in the end. The word is new.

:::piece cutpaste
:::

*Press two corners to cut, and then a letter that lies in both parts to glue.* Try to bring $a\,b\,c\,a\,b\,c$ into a form in which the two sides with the same letter are always neighbours.

## Three moves

Capital letters stand for pieces of a word, and they may be empty. $X^{-1}$ is the piece $X$, read backwards, with all directions changed. Where one begins to read does not matter, and one may read the whole word backwards.

:::try twist
A letter that occurs twice in the *same* direction. Show that the word $a\,X\,a\,Y$ gives the same surface as $c\,c\,Y\,X^{-1}$.
+++ A hint
Cut from the end of the first $a$ to the end of the second. Call the cut $c$. Then glue along $a$. You have to turn one of the parts over.
+++ Ours
The cut $c$ leads from the end of the first $a$ to the end of the second. It makes two parts, with the words $X\,a\,c^{-1}$ and $c\,Y\,a$. Begin both with $a$, and they are
$$a\,c^{-1}X \quad\text{and}\quad a\,c\,Y .$$
To glue along $a$, turn the first part over. Its word is now $X^{-1}c\,a^{-1}$. Lay its side $a$ on that of the second. The sides $a$ vanish inside, and the new border is $c\,Y\,X^{-1}c$. Read it from the last letter on: $c\,c\,Y\,X^{-1}$.
:::

What is a piece $c\,c$ in a word? Cut it off with a line. It is a disc with the word $c\,c\,d$, where $d$ stays open. Fold it up, and it is a Möbius band with the edge $d$. (Cut the strip of the band across, and look.) So a piece $c\,c$ is a hole in the surface into which a Möbius band has been sewn. We call this a *twist*.

:::try handle
Now a word in which each letter occurs once in each direction. Suppose that two letters are *entangled*: the word is $a\,X\,b\,Y\,a^{-1}Z\,b^{-1}T$. Show that a cut from the end of the first $a$ to the beginning of $a^{-1}$, glued along $b$, gives
$$a\,c\,a^{-1}\,Z\,Y\,c^{-1}\,X\,T .$$
Then do the *same* once more, with $c$ and $a^{-1}$ in the place of $a$ and $b$. What comes out?
+++ A hint
The parts after the first cut are $X\,b\,Y\,c^{-1}$ and $c\,a^{-1}Z\,b^{-1}T\,a$. Here nothing has to be turned over.
+++ Another hint
For the second time read the word from $c$ on: $c\,a^{-1}\,(ZY)\,c^{-1}\,(XT)\,a$. This is the old form with an empty piece in two places. Which ones?
+++ Ours
The first part, from $b$ on, is $b\,(Y\,c^{-1}X)$. The second, from $b^{-1}$ on, is $b^{-1}(T\,a\,c\,a^{-1}Z)$. Glued along $b$ they give $Y\,c^{-1}X\,T\,a\,c\,a^{-1}Z$. Read from $a$ on, it is $a\,c\,a^{-1}\,Z\,Y\,c^{-1}\,X\,T$.

Now begin with $c$: it is $c\,a^{-1}\,(ZY)\,c^{-1}\,(XT)\,a$. Compare it with the old form $a\,X\,b\,Y\,a^{-1}Z\,b^{-1}T$. Here $c$ plays the part of $a$, and $a^{-1}$ plays the part of $b$. The old $X$ and $T$ are empty, the old $Y$ is $ZY$, and the old $Z$ is $XT$. With a new cut $d$ the same step gives
$$c\,d\,c^{-1}\,(XT)(ZY)\,d^{-1} .$$
From $d^{-1}$ on this is $d^{-1}c\,d\,c^{-1}\;X\,T\,Z\,Y$.
:::

So the two letters stand together at the front, and the rest of the word stands behind. What is a piece $a\,b\,a^{-1}b^{-1}$? Cut it off as before. It is a torus with a hole, and it is sewn into a hole of the rest. From outside it looks like the handle of a cup. We call it a *handle*.

:::try tidyup
Show that every word gives the same surface as one of these: $a\,a^{-1}$, or a row of twists and handles. Use the two moves, and strike out $a\,a^{-1}$ wherever it stands side by side. In one case you will need one more cut.
+++ A hint
First the letters that occur twice in the same direction. Does the first move spoil a twist that is there already?
+++ Another hint
Then only letters are left that occur once in each direction. If no $x\,x^{-1}$ stands side by side, take a pair $x \dots x^{-1}$ that is as close together as possible, and look at a letter between.
+++ Ours
*Striking out.* If $a\,a^{-1}$ stands side by side and the word has other letters, fold the two sides together. The border closes up without them.

*Same direction.* As long as some letter occurs twice in the same direction and not side by side, use the first move. It makes a new twist in front. A twist that is there already lies within $X$ or within $Y$, so its two letters stay side by side, possibly read backwards. So each time there is one twist more, and the number of letters is the same. This comes to an end. Then we have some twists, and between them other letters, each once in each direction. Letters that belong to no twist and to no handle we call *loose*.

*Entangled.* Choose a loose letter $x$ whose two places are as near to each other as possible, with a piece $U$ between them. Suppose that $U$ contains loose letters. If such a letter had its partner in $U$ too, it would be nearer to it. So its partner is outside, and the two letters are entangled. Use the second move. It makes a handle, and there are two loose letters fewer. It moves the pieces $X, Y, Z, T$ as wholes, and each twist or handle that is there already lies in one of them, so none is torn.

*Not entangled.* Suppose that $U$ has no loose letters. If it is empty, strike out $x\,x^{-1}$. If not, $U$ is a row of twists and handles, and the word is $x\,U\,x^{-1}R$. It gives the same surface as $U\,R$. For glue the two sides $x$, and the polygon becomes a ring with $U$ along one rim and $R$ along the other. (If $R$ is empty, that rim is a single point.) Its middle line cuts the surface into the polygon $U$ with a round hole and the polygon $R$ with a round hole. Now take $U\,R$, and cut between $U$ and $R$ from corner to corner. Each twist and each handle begins and ends in one corner, so $U$ begins and ends in one corner too. So the cut is a closed line after the gluing, and the two parts are again $U$ with a hole and $R$ with a hole. So the loose letter $x$ can go.

When no loose letters are left, only twists and handles are there. If everything has been struck out down to the last pair, the word is $a\,a^{-1}$.
:::

The word $a\,a^{-1}$ is a purse that is sewn up, and it is a ball. So every word gives a ball with twists and handles. One can still save something.

:::try mixed
A twist changes a handle into two twists: the words $c\,c\,a\,b\,a^{-1}b^{-1}R$ and $h\,h\,g\,g\,e\,e\,R$ give the same surface. Use the first move, once backwards and then three times forwards.
+++ A hint
The first move says that $c\,c\,Y\,X^{-1}$ is as good as $d\,X\,d\,Y$. Let $Y = a\,b$, and let $X^{-1}$ be the rest.
+++ Another hint
You get $d\,R^{-1}\,b\,a\,d\,a\,b$. Now $b$, $a$ and $d$ occur twice in the same direction. Go on with $b$.
+++ Ours
With $Y = a\,b$ and $X^{-1} = a^{-1}b^{-1}R$ we have $X = R^{-1}b\,a$. So the word is as good as $d\,R^{-1}b\,a\,d\,a\,b$.

*The letter $b$.* Read from the last letter on: $b\,(d\,R^{-1})\,b\,(a\,d\,a)$. The first move gives $e\,e\,(a\,d\,a)(R\,d^{-1})$.

*The letter $a$.* Read $a\,(d)\,a\,(R\,d^{-1}e\,e)$. The move gives $g\,g\,(R\,d^{-1}e\,e)(d^{-1})$.

*The letter $d$.* Read from the first $d^{-1}$ on: $d^{-1}(e\,e)\,d^{-1}(g\,g\,R)$. The move gives $h\,h\,(g\,g\,R)(e\,e)^{-1}$. The last piece is again a twist. Read the word from it on, and it is $e^{-1}e^{-1}h\,h\,g\,g\,R$: three twists, and then $R$.
:::

:::law Every surface from one polygon
Glue the sides of a polygon in pairs, in any way. The result is a ball, or a ball with some handles, or a ball with some twists.
:::

If some sides stay open, they form closed lines, the borders. Sew a disc into each of them, tidy up, and cut the discs out again. So then one has one of these surfaces with some round holes.

## Which one is it?

Must one cut and glue each time to learn which surface it is? Two questions are enough. Does each letter occur once in each direction? If so, nobody who walks on the surface comes back mirrored, and there are only handles. The other question is a number.

:::try count
After the gluing, let the surface have $V$ corners, $E$ edges and one face. Show that $V - E + 1$ is $2 - 2g$ for a ball with $g$ handles and $2 - k$ for a ball with $k$ twists. What do the moves do to the number?
+++ A hint
In the word of a twist or a handle: which corners are glued together?
+++ Ours
In $a\,b\,a^{-1}b^{-1}$ all four corners are glued into one, and the piece begins and ends in this corner. The same is true for $c\,c$. So in a row of handles or twists there is one corner in all. With $g$ handles there are $2g$ letters, which gives $1 - 2g + 1$. With $k$ twists there are $k$ letters, which gives $1 - k + 1$. For $a\,a^{-1}$ there are two corners and one edge, which gives $2$.

A cut from corner to corner adds one edge and one face. To glue takes away one edge and one face. To strike out $a\,a^{-1}$ takes away one edge and the corner between. So the number never changes. One can take it from the first word and need not cut at all.
:::

So for $a\,b\,c\,a\,b\,c$ we count the corners. There are three, so the number is $3 - 3 + 1 = 1$. The letters occur in the same direction, so it is a ball with one twist. The Klein bottle $a\,b\,a^{-1}b$ has one corner and the number $0$, and it is a ball with two twists.

Different numbers mean different surfaces, however they are glued. The idea is this. If two nets are drawn on one surface, lay one on the other, and make a corner wherever they cross. If they cross only finitely often, both have been refined to the same net, and a new corner on an edge or a new edge through a face changes nothing in $V - E + F$. But two lines can cross infinitely often, and so [the proof](A:top.surfaces.classification) goes another way. It compares the closed walks on the two surfaces, and finds the number and the answer to the first question in them. *So the surfaces that one can glue from a polygon are completely known: a number, and yes or no.*

# A frame that moves
@ What shape has the set of all shapes?

Take five rods of equal length and join them by hinges to a closed frame, a pentagon that can move. Lay it flat on a table, and nail down one rod. The others may move, and they may lie across one another. How many shapes has the frame?

There are infinitely many, of course. But they form a space, as the chords did: two shapes are near if all hinges are near. What does this space look like?

:::piece frame
:::

*Pull the two hinges, and flip the top.* The frame is on the left. On the right you see where you are.

Here the space comes to us in another way. We do not glue anything. We make a *list with a condition*. Let the nailed rod be $AB$, with length $1$. Let $E$ be the hinge next to $A$, and $C$ the hinge next to $B$, and $D$ the last one. A shape is a list $(C, D, E)$ of points such that
$$|AE| = |BC| = |CD| = |DE| = 1 .$$
Maps *into* such a space are easy: a motion of the frame is a motion of each hinge, and the conditions must hold at each moment. In this respect it is the opposite of a glued space, where maps *out* are easy. But what the space looks like, the conditions do not say. To see it we have to find names, and glue.

:::try names
$C$ runs on a circle round $B$, and $E$ on a circle round $A$. Suppose that both are given. How many places are there for $D$? When are there none, and when are there infinitely many?
+++ Ours
$D$ has the distance $1$ from both $C$ and $E$. If $|CE| < 2$ and $C \ne E$, there are two places, one on each side of the line $CE$. If $|CE| = 2$, there is one, in the middle. If $|CE| > 2$, there is none. And if $C = E$, then $D$ can be anywhere on a circle round this point.
:::

So the names are: a place for $C$, a place for $E$, and a side for $D$. The places for $C$ and $E$ are two circles, and all pairs of them form a torus. Let us draw it as a square, with the angle $s$ for $C$ on one side and the angle $t$ for $E$ on the other. We need two copies, one for each side of $D$. Out of both we cut the region where $|CE| > 2$, and we have to be careful where $C = E$.

:::try hole
Measure the angles such that $C = B + (\cos s, \sin s)$ and $E = A - (\cos t, \sin t)$, where $B - A = (1, 0)$. Calculate $|CE|^2$. Where is it $0$? And show that the region where $|CE| > 2$ is one piece without holes, like a disc. For this let $s$ and $t$ run from $-180°$ to $180°$.
+++ A hint
You should get $|CE|^2 = 3 + 2F$ with $F = \cos s + \cos t + \cos(s - t)$. So the region is $F > \frac12$. Where is $F$ largest?
+++ Another hint
Walk from $s = t = 0$ straight outwards. As long as $|s|$, $|t|$ and $|s - t|$ are all below $180°$, each of the three cosines falls or stays. What is $F$ on the line where one of the three reaches $180°$?
+++ Ours
We have $C - E = (1 + \cos s + \cos t,\ \sin s + \sin t)$. Squared and added, this is $1 + 1 + 1 + 2\cos s + 2\cos t + 2(\cos s\cos t + \sin s\sin t)$, that is, $3 + 2F$.

*$C = E$.* Then $|BC| = |AE| = |AB| = 1$, so $C$ is the third corner of an equilateral triangle over $AB$, above or below. These are *two* points of the square.

*The region.* At $s = t = 0$ we have $F = 3$. Look at the part $H$ of the square where $|s - t| \le 180°$ too. On each straight way outwards from the middle, $F$ falls strictly as long as one is inside $H$. On the border of $H$ one of the three angles is $\pm180°$. If it is $s$, then $F = -1 + \cos t - \cos t = -1$, and likewise for the others. So on each way there is exactly one place where $F$ passes $\frac12$, and the region inside $H$ is a disc.

Outside $H$ there are two triangles in the corners of the square. In one of them $s = 180° - u$ and $t = v - 180°$ with $u, v \ge 0$ and $u + v \le 180°$. There $F = \cos(u + v) - \cos u - \cos v$. Now
$$1 + \cos(u + v) = 2\cos^2\tfrac{u+v}2 ,$$
$$\cos u + \cos v = 2\cos\tfrac{u+v}2\cos\tfrac{u-v}2 ,$$
and $\cos\frac{u+v}2 \le \cos\frac{u-v}2$, since $|u - v| \le u + v \le 180°$. So $F \le -1$, and the region does not come there. The other triangle is its mirror image.
:::

So from each torus one disc is cut out. On its rim $|CE| = 2$, and there the two sides for $D$ are the same. *There the two copies are glued along the rim.* It remains to see what happens near the two points with $C = E$.

:::try tube
Near such a point, with $C$ and $E$ very close together, cut a small disc out of each of the two copies. What fills the gap? The frame has one more freedom there: $D$ runs round a whole circle when $C = E$.
+++ A hint
Let $D$ look in the direction $\varphi$ from the middle of $C$ and $E$. Then the arrow from $E$ to $C$ is at a right angle to it. It is known as soon as one knows its length, and on which side it points.
+++ Ours
The arrow $w$ from $E$ to $C$ is at a right angle to the direction $\varphi$ in which $D$ lies, seen from the middle. So $w = r\,n$, where $n$ is the direction $\varphi$ turned by $90°$, and $r$ is a small number that may be positive, zero or negative. So the shapes near $C = E$ have the names $(\varphi, r)$. Each has exactly one. (Near the triangle, $C$ and $E$ are known from the small arrow $w$ between them, because the arms $BC$ and $AE$ do not point in the same line.)

That is a short tube: a circle for $\varphi$, and a small interval for $r$. For $r > 0$ the hinge $D$ lies on one side of the arrow from $E$ to $C$, and for $r < 0$ on the other. So one end of the tube is sewn to the one copy, and the other end to the other. In the middle, for $r = 0$, is the circle of shapes with $C = E$.
:::

So the space is two tori, each with three holes, and each hole of the one is joined to a hole of the other. We could call that a description. But we know all closed surfaces, and so it must be on the list.

:::try genus
Which surface is it?
+++ A hint
A torus has $V - E + F = 0$. What does a hole change? And what happens if one glues along a closed line?
+++ Another hint
Is there a walk on which one comes back mirrored? The second copy may be laid down as a mirror image of the first.
+++ Ours
To cut out a disc is to take away one face. So a torus with three holes has the number $-3$. On a closed line there are as many corners as edges. So gluing along closed lines changes nothing, and neither does a tube, which has the number $0$. The whole surface has $-3 - 3 = -6$.

Nobody comes back mirrored. A flag that crosses a rim turns into its mirror image when it is seen on the square of the other copy, since one passes from the outside of the hole to the outside of the same hole. (At the tubes it is the same: as $r$ goes through $0$, the arrow $w$ shrinks to nothing and grows again in the opposite direction, while $\varphi$ goes on turning the same way round.) So lay the second copy down as a mirror image. Then nothing changes at any of the three joints, and on a torus nothing changes either.

So it is a ball with $g$ handles, and $2 - 2g = -6$. *The shapes of a frame of five equal rods form a ball with four handles.*
:::

This says something about rods on a table. The surface is in one piece, so every shape can be moved into every other, also into its own mirror image, without lifting anything and without bending a rod. And no single dial, and no pair of dials, can name the shapes one by one without a jump, for the surface is neither a circle nor a torus.

:::read R:dev.top.limits.pushout.factor.two-climbers | How do gluing and matching work with spaces?
Two climbers keep the same height at every moment. The pairs of places where they may be form a space that is made by a condition, as here.
:::

:::answer 2
The chords were glued, and the frame was given by conditions. **How is a new space made from old ones?** Say what the two ways are, and what each of them is good for.
:::

# Too much glue
@ What does the new space forget?

Where does the circle of notes come from? A note has a frequency, a number $x > 0$, and an octave higher the string swings twice as fast. So the notes are the numbers $x > 0$, and $x$ and $2x$ get the same name. The whole half-line is glued, each number to its double.

:::try octave
Show that the result is a circle. Then add the frequency $0$, silence, which is its own double. Which continuous functions are there on the space that one gets now?
+++ A hint
For the circle, a part of the half-line has names enough. Which part, and what is glued there?
+++ Another hint
Let $f$ be a continuous function with $f(2x) = f(x)$. Compare $f(x)$ with $f\left(\frac x2\right)$, $f\left(\frac x4\right)$, and so on.
+++ Ours
Every $x > 0$ can be doubled or halved until it lies between $1$ and $2$. So the numbers from $1$ to $2$ have names enough, and there only $1$ and $2$ mean the same. That is a thread with its two ends glued. (A function with $f(2x) = f(x)$ that is continuous from $1$ to $2$ is continuous everywhere, for the other parts are copies of this one, and they fit together at their ends.)

With silence it is quite different. We have $f(x) = f\left(\frac x2\right) = f\left(\frac x4\right) = \dots$, and these numbers come nearer and nearer to $0$. So $f(x) = f(0)$ for every $x$. *Only the constant functions are left.* One single point has been added to a circle, and no function can tell any two places apart any more.
:::

Without silence each place keeps a distance from the others. With it, every place has names as near to $0$ as one likes, and a function that does not jump has to give all of them the value at $0$. One might say that the point $0$ is to blame, and leave it out. But the same can happen with no such point.

The octave is not the only interval that sounds pure. If one string swings three times while the other swings twice, we hear a *fifth*, and $5$ to $4$ is a *third*. Suppose that we call two notes the same whenever their frequencies are to each other as two whole numbers.

:::piece names
:::

*Move the note, and let larger whole numbers in.* All the marks are names of one place.

:::try constant
Which continuous functions are there on this space, without silence? Has it more than one place?
+++ A hint
Let $x$ and $y$ be two frequencies. How near to $y$ can one come with the names of $x$?
+++ Ours
The names of $x$ are the numbers $\frac pq\,x$. The fractions come as near as one likes to the number $\frac yx$, for among the fractions with the denominator $q$ one differs from it by less than $\frac1q$. So the names of $x$ come as near as one likes to $y$. If $f$ is continuous and has the same value at all names of $x$, then $f(y) = f(x)$. So again there are only the constant functions.

Still there are many places. The numbers $1$ and $\sqrt2$ are not to each other as whole numbers, so they are two different places.
:::

So this space has different places, and no continuous function to the numbers can tell any two of them apart. It is the same with every map to a plane or to a space. So it is not the same as any set that we could draw, and our law for recognising a glued space cannot help. *Not every glue gives a shape.* There is still something to be studied here. But for that one must look at the glue itself, and not only at the result.

:::read R:dev.top.built.orbit-space.when-orbits-stay-apart | When do the orbits of a group form a good space?
If a group does the gluing, one can say exactly when places can be kept apart.
:::

## What the plan never knew

**It does not know the position in space.** The band with two half twists has the plan of the plain ring. A knotted ring of string has the plan of a round one. Who asks about knots must keep the space round about as well.

**It does not know distances.** A torus from a square and one from a long rectangle are the same space. On the one a straight walk home may be much longer than on the other.

**It does not tell when two results are the same.** For polygons there was a number, and a yes or no. Glue solid bodies along their faces, and it becomes much harder. *On trust:* in four dimensions and more there is no method at all. No computer program can take two such lists of gluings, always stop, and say correctly whether the two spaces are the same. For surfaces it is a matter of counting corners.

# Your turn
@ Which names mean one place?

In each problem somebody has to find good names, and then ask which of them agree. Open the hints late.

## Four problems

:::try square
**All squares.** Glue the four sides of a square in pairs, in every possible way. Which surfaces occur? Which words give the same one?
+++ A hint
Equal letters are neighbours, or they are opposite. For each letter there are the same direction and the opposite one.
+++ Ours
*Opposite sides glued.* $a\,b\,a^{-1}b^{-1}$ has one corner, number $0$, no twist: the torus. $a\,b\,a^{-1}b$ has one corner and a letter in the same direction twice: a ball with two twists, the Klein bottle. $a\,b\,a\,b$ has two corners, number $1$: a ball with one twist.

*Neighbours glued.* $a\,a\,b\,b$ has one corner and two twists: the Klein bottle again. $a\,a\,b\,b^{-1}$: strike out $b\,b^{-1}$, and $a\,a$ is left, one twist. $a\,a^{-1}b\,b^{-1}$: the ball.

So there are four surfaces. That $a\,b\,a^{-1}b$ and $a\,a\,b\,b$ are the same means that a Klein bottle consists of two Möbius bands, sewn together along their edges, for that is what $a\,a\,b\,b$ says.
:::

:::try lines
**All straight lines.** What space do all straight lines in the plane form? Two lines are near if, inside a large circle, they are near. Then show that one cannot choose a side for each line, and call it the right side, without a jump.
+++ A hint
Choose a point $0$. A line is known from the direction at a right angle to it and from its distance from $0$.
+++ Another hint
Let the direction $\theta$ run from $0°$ to $180°$ only, and let the distance have a sign.
+++ Ours
Let the line $(\theta, p)$ consist of all points whose component in the direction $\theta$ is $p$, with $0° \le \theta \le 180°$ and any number $p$. Each line has one such name, except that $(180°, p)$ and $(0°, -p)$ are the same line. So we have a strip that is infinitely wide, with the ends glued upside down. Squeeze the width into the interval from $-1$ to $1$, without its ends. *The lines form a Möbius band without its edge.*

Turn a line slowly about a point, by $180°$, and let the chosen side move with it. If there is no jump, the chosen side is turned by $180°$ too. But the line is the old one, and the chosen side is now the other side of it. So there is a jump somewhere.
:::

:::try triads
**Three notes.** What space do all chords of three notes form, without an order and with repetition allowed? Where in it are the chords of three equal notes, and those of three notes at equal distances?
+++ A hint
Go upwards from the first note. The three gaps $a$, $b$, $c$ have the sum $1$. Which figure do all such triples of gaps form? For the place take a kind of middle.
+++ Another hint
Let the notes be $x$, $x + a$, $x + a + b$, and let $m = x + \frac{2a + b}3$ be their mean. Now call the second note the first. What happens to the gaps and to $m$?
+++ Ours
The triples $(a, b, c)$ of numbers $\ge 0$ with the sum $1$ form an equilateral triangle. If one begins with the second note, the notes are $x + a$, $x + a + b$, $x + 1$. The gaps are $b, c, a$, and the mean is $m + \frac13$. So $(m; a, b, c)$ and $(m + \frac13; b, c, a)$ are names of the same chord. The third name comes from doing it once more.

So let $m$ run from $0$ to $\frac13$. We have a prism over a triangle, and its ends are glued *after a third of a turn*. It is a solid ring, a tyre filled up.

In the middle of the triangle is $a = b = c = \frac13$. These chords, three notes at equal distances, form the closed line in the middle of the ring. The corners of the triangle, such as $(1, 0, 0)$, are three equal notes. The three long edges of the prism go on in one another and make *one* closed line on the surface of the ring, which goes round three times before it closes.

As with two notes, no rule can give an average of three directions that does not jump, does not depend on the order, and gives $x$ for $x, x, x$. Push this line to the middle, and it runs along the middle line three times. So $1$ would be a multiple of $3$.
:::

:::try turns
**All turns of a ball.** Every way to turn a ball about its centre is a turn about an axis. Find names for all turns, as points of a solid ball. Which names agree? Which surface do the half turns form? Show that one cannot give each half turn an axis *with a direction* without a jump.
+++ A hint
Let the point lie on the axis, and let its distance from the centre be the angle. Angles up to $180°$ are enough.
+++ Ours
Look at the axis from one end or from the other, so that the turn goes against the clock with an angle between $0°$ and $180°$. Put a point on this end of the axis, at a distance from the centre that is equal to the angle. So the names are the points of a solid ball of radius $180$. The centre is the motion that does nothing. Every other turn by less than $180°$ has exactly one name. A half turn has two, since from both ends it goes against the clock by $180°$. So *opposite points of the surface are glued, and nothing else*.

The half turns are the surface of a ball with opposite points glued. One half of the surface, with its rim, has enough names, and on the rim opposite points agree. That is a disc with the word $a\,a$, a ball with one twist.

Suppose that each half turn has an axis with a direction, $u$. Take the half turn with the axis through $x$, and let the axis move slowly along a great circle until its end $x$ has come to $-x$. Then $u$ moves with it, without a jump, and if it was $x$, it is now $-x$. But the half turn is the one from the beginning. So it would have two directions.
:::

## Still open

Otto Toeplitz asked in 1911 whether every closed curve that does not cross itself contains the corners of a *square*. For smooth curves the answer is yes, and Joshua Greene and Andrew Lobb proved in 2020 that on a smooth curve one finds rectangles of every shape. For all curves it is not known. One would like to take a wild curve as a limit of smooth ones and follow the squares. But the squares may shrink to a point on the way, and nobody knows how to prevent it.

:::answer 3
**How is a new space made from old ones?** Answer for the last time. What must be given, how does one test it, and what may be lost?
:::

:::ours
**Our answer.** One gives names to places. A list with conditions is one way: all pairs, all frames, all triples of gaps. There one knows at once what it means to move *in* the space, since each member of the list moves. The other way is glue: one says which names mean the same place. There one knows at once which maps go *out of* the space, since they are the maps that give the same value to names of the same place. Both say completely what the new space is, though nobody has seen it.

Most spaces need both. The chords of two notes are lists in which the order does not count, and so they make a twisted band. The shapes of a frame are lists that satisfy conditions, and one learns what they look like by cutting them into sheets and sewing these together. For surfaces the sewing has only few results: a ball, handles, or twists.

What comes out may be something that has no room in space, and this can be used. If the pairs of points on a curve formed no rectangle, a twisted band would lie where none can lie. But the glue can also be too strong. If each place has names nearly everywhere, no continuous function sees anything any more.
:::

:::found
- Why a band that is cut along its middle stays in one piece
- What a glued space is, by the maps out of it, and how to recognise it
- All chords of two notes: a Möbius band, and so no average of two directions
- Four corners of a rectangle on every closed curve
- All surfaces that one can glue from a polygon, with a proof by scissors
- Five rods and four handles
- A glue that leaves nothing to be seen
- The spaces of all lines, of all chords of three notes and of all turns
:::
