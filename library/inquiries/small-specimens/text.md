title: What a group remembers
question: What can be found again if only the group is left?
design: small-specimens
needs: groups and their isomorphisms, the motions of the plane, vectors and right angles
colour: #0b5c6b
form: chapters

# Only the products
@ Where are the points, if nobody shows them?

Take a sheet of paper without end and all its *motions*, that is, all maps of the plane to itself that leave every distance as it is. There are the turns about all points, the shifts, the reflections in all lines, and the glides, which are a reflection and a shift along its line. Two motions can be done one after the other, and that is again a motion.

Now somebody writes a strange letter on each motion, and then takes the paper away. All that is left is the answer to one kind of question: *what is this motion followed by that one?* There is no point and no line any more, no distance and no angle. There are only letters, and a huge table of products.

Could you find the paper again?

:::try twice
Begin with the motions that undo themselves: done twice, they are nothing, but once they are not. Which ones are they?
+++ A hint
Go through the four kinds.
+++ Ours
We leave out the motion that does nothing. A shift that moves something is, done twice, a shift by twice as much, so it is not nothing. A glide done twice is a shift by twice its shift, and this is nothing only if the glide is a mere reflection. A turn by $\theta$ done twice is a turn by $2\theta$, and among the turns that move something this is nothing only for the half turn. A reflection done twice is nothing. So these are exactly the *half turns* and the *reflections*.
:::

There is one half turn for each point, and one reflection for each line. So the points and the lines are still there! Each stands in the table under a letter, and one finds them by asking which letters are nothing if they are done twice, but not if they are done once. But they lie in one heap.

:::piece box
:::

*Eight of these letters have been taken out of the heap.* For each two of them you see how often their product must be repeated until it is nothing. Two reflections make a turn by twice the angle between their lines, or a shift, if the lines are parallel. Which letters are points, and which are lines?

From now on we do not distinguish between a point and the half turn about it, nor between a line and the reflection in it. We write $P, Q, R$ for points and $a, b, c$ for lines. So $aP$ is a motion: first the half turn about $P$, then the reflection in $a$. We read products from the right, and $1$ is the motion that does nothing.

One product will be needed again and again. Let $a$ be a line, and let $g$ be a motion that carries $a$ to the line $b$. How does one get the reflection in $b$, if one has only $a$ and $g$?

:::piece detour
:::

*Go back with $g^{-1}$, reflect in $a$, and go forward again with $g$.* The flag arrives where the reflection in $b$ would have put it. So $gag^{-1} = b$. In the same way $gPg^{-1}$ is the half turn about the point to which $g$ carries $P$. We call $gsg^{-1}$ a *copy* of $s$. (The usual word is *conjugate*.)

:::try tell
How can one see from products alone which letters are points and which are lines? You may use every motion in the table, not only the eight.
+++ A hint
Which pairs of these motions commute? Can two half turns do so?
+++ Another hint
Every line can be carried to every other line, and every point to every other point. So the copies of a line are all lines, and the copies of a point are all points.
+++ Ours
Two half turns about different points never commute. $PQ$ is a shift by twice the way from $Q$ to $P$, and $QP$ is the shift in the opposite direction.

Two reflections in lines at a right angle do commute, and each line can be carried to one that is perpendicular to it.

So a letter $s$ with $s^2 = 1$, $s \ne 1$ is a line exactly if there is a motion $g$ such that $s$ and its copy $gsg^{-1}$ are different and commute. This is a sentence about products only.
:::

So we have the points and the lines, each in its own heap. But a heap of points and a heap of lines is not yet a plane. Which points lie on which lines?

:::try words
Say each of these with products. (a) The point $P$ lies on the line $a$. (b) The lines $a$ and $b$ are perpendicular. (c) $a$ and $b$ are parallel. (d) $M$ is the midpoint of $P$ and $Q$. (e) $P$ and $Q$ are mirror images of each other in $a$.
+++ A hint
What is $aPa$?
+++ Ours
(a) $aPa$ is the half turn about the mirror image of $P$. So it is $P$ exactly if $P$ is its own mirror image, that is, if $P$ lies on $a$. So $P$ lies on $a$ exactly if $aP = Pa$.

(b) $aba$ is the reflection in the mirror image of $b$ in $a$. This is $b$ itself exactly if $b = a$ or $b$ is perpendicular to $a$. So $a \perp b$ exactly if $ab = ba$ and $a \ne b$.

(c) If they are different, there is no point that commutes with both.

(d) $MPM = Q$. &nbsp; (e) $aPa = Q$.
:::

:::law The dictionary
In the group of the motions of the plane, points and lines are the elements $s \ne 1$ with $s^2 = 1$. A line is one that commutes with a copy $gsg^{-1}$ that is *different* from itself. A point never does. A point $P$ lies on a line $a$ exactly if $Pa = aP$. Two different lines $a$ and $b$ are perpendicular exactly if $ab = ba$, and then $ab$ is their common point.
:::

So the paper is not lost. *The table is the paper, written in another script.* Whoever has the table can say where the lines cross, which triangles have a right angle, and where the middle of two points is.

To write geometry wholly in this script is the plan of Friedrich Bachmann's book *Aufbau der Geometrie aus dem Spiegelungsbegriff*, a geometry built from reflections alone ([told here](https://arxiv.org/abs/2003.02881)).

:::read R:dev.grp.portrait.corners-inside.only-the-table | Can the triangle be found again in the table of its six motions?
The same search with six letters, which one can do completely by hand.
:::

But a language is good for more than names. Can one also *argue* in it?

# Proofs without a picture
@ Can one prove theorems about triangles in a group?

A theorem of geometry must now be a sentence about products. Then its proof should be a calculation. Let us try.

First we need one fact that brings the picture and the calculation together. Two reflections make a turn or a shift. What do three make?

:::law Three mirrors
Let $a$, $b$, $c$ be three lines through one point, or three parallel lines. Then $abc$ is again a line, and it goes through the same point, or it is parallel to the three.
:::

:::try threemirrors
Prove it.
+++ A hint
What do you have to know about $a$ and $b$, to know the motion $ab$?
+++ Ours
Let the lines go through $O$. The motion $ab$ is the turn about $O$ by twice the angle from $b$ to $a$. It does not matter where the two lines lie, only the angle between them. So turn the pair about $O$, until the second line is $c$. Then the first one has become some line $d$ through $O$, and $dc = ab$. As $c^2 = 1$, we get $d = abc$.

For parallel lines $ab$ is the shift by twice the distance from $b$ to $a$. Push the pair until the second line is $c$. The rest is the same.
:::

It looks harmless. But it contains many of the theorems on triangles.

:::piece bisectors
:::

*Pull the corners.* If one folds the paper along $u$, then $P$ comes to lie on $Q$. So $uPu = Q$, and we call $u$ the *fold* of $P$ and $Q$. In the same way $v$ is the fold of $Q$ and $R$. They meet in the point $O$. Where will the fold of $P$ and $R$ run? Say it first, and then let it be drawn.

:::try circum
Show without any distance that the three folds of a triangle go through one point.
+++ A hint
Find a motion made of $u$ and $v$ that carries $P$ to $R$. It is not a reflection yet.
+++ Another hint
Let $d$ be the line through $O$ and $P$. What is $vud$?
+++ Ours
$P$, $Q$, $R$ are not on one line, so $u$ and $v$ are not parallel. They meet in a point $O$. All three of $d$, $u$, $v$ go through $O$. By the law on three mirrors $w = vud$ is a line through $O$. Follow the point $P$: $d$ leaves it where it is, $u$ carries it to $Q$, and $v$ carries it on to $R$. So $w$ is the fold of $P$ and $R$, and it goes through $O$.
:::

One line of calculation, and no circle, although $O$ is of course the centre of the circle through the three corners.

:::try angles
Let three lines form a triangle. Show in the same way that the lines that halve its angles go through one point.
+++ A hint
A line that halves the angle between $a$ and $b$ carries $a$ to $b$. What takes the place of $d$? Which line through the point $O$ does something harmless with $a$?
+++ Another hint
Let $u$ halve the angle between $a$ and $b$, and $v$ the one between $b$ and $c$. Take the line $d$ through $O$ that is perpendicular to $a$. Then follow $a$. In the end look which of the two lines that halve the angle between $a$ and $c$ you have got.
+++ Ours
Let $a$, $b$, $c$ be the sides, $u$ the line that halves the inner angle between $a$ and $b$, and $v$ that between $b$ and $c$.

First we need a point $O$ on both lines, inside the triangle. Let $X$, $Y$, $Z$ be the common points of $a$ and $b$, of $b$ and $c$, and of $a$ and $c$. The line $u$ goes through $X$ into the triangle and leaves it through a point between $Y$ and $Z$. So $Y$ and $Z$ lie on different sides of $u$. In the same way $v$ goes from $Y$ to a point $V$ between $X$ and $Z$, and $V$ lies on the same side of $u$ as $Z$. So $Y$ and $V$ lie on different sides of $u$, and $u$ meets $v$ in a point $O$ between them. This point lies inside the triangle.

Let $d$ be the line through $O$ that is perpendicular to $a$. Then $w = vud$ is a line through $O$. It carries $a$ to $a$, then to $b$, then to $c$.

There are two lines that carry $a$ to $c$. They are perpendicular to each other, and go through the common corner of $a$ and $c$. One halves the inner angle and goes through the inside of the triangle. The other does not touch the inside. As $w$ goes through $O$, which lies inside, it is the first.
:::

In the last step we looked at the picture, for the word *inside* is not in our dictionary. Can it be said with products at all?

## Points only

:::try threepoints
What is the product $PQR$ of three points? Show that $PQR = RQP$.
+++ A hint
Take vectors. The half turn about $P$ carries $x$ to $2P - x$.
+++ Ours
First $R$: $x$ goes to $2R - x$. Then $Q$: this goes to $2Q - 2R + x$. Then $P$: to $2(P - Q + R) - x$. So $PQR$ is the half turn about the point $P - Q + R$. It is the fourth corner of the parallelogram in which $Q$ lies opposite to it. The formula is the same if $P$ and $R$ are exchanged.
:::

So three points make a point, as three lines through one point make a line. With this a riddle can be solved.

:::piece middles
:::

*Somebody drew a figure with five corners, marked the midpoints of its five sides, numbered them in the order of the sides, and wiped out everything else.* Can the figure be found again? (It may be flat, or cross itself, and some of its corners may fall together.) Take any point as the first corner and go on: half a turn about the first midpoint, half a turn about the second, and so on. Pull the starting point until the way closes.

:::try midpoints
Show that for five numbered midpoints there is always exactly one figure, if one also allows flat ones, ones that cross themselves, and corners that fall together. How do you find it at once? What happens with four?
+++ A hint
What is the product of all five half turns?
+++ Ours
Let $M_1, \dots, M_5$ be the midpoints. If $A$ is the first corner, the others are $M_1A M_1$, and so on. After five steps one is at the point to which the motion $M_5M_4M_3M_2M_1$ carries $A$. A product of three points is a point, so a product of five is one, too. So the motion is a half turn about some point $C$. It leaves only $C$ alone. So the way closes exactly if one starts at $C$. To find $C$, start anywhere, at $A$, and go round once to $A'$. Then $C$ is the midpoint of $A$ and $A'$.

With four midpoints the product is a shift. If it is not nothing, the way never closes, wherever one starts. If it is nothing, it closes always, from every point. It is nothing exactly if $M_3M_2M_1 = M_4$. So the midpoints of the sides of any figure with four corners are the corners of a parallelogram, which may be flat.
:::

:::answer 0
You have only letters and their products, and you have found points, lines, right angles and midpoints, and even proofs. **What can be found again if only the group is left?** Is anything lost? What would you ask the table that it could not answer?
:::

# What is lost
@ Can the table say how large the paper is?

Take two different points $P$ and $Q$. *How far are they from each other?* The table should be asked for a number.

Suppose that somebody has a photograph of the paper, twice as large. For each motion of the paper there is a motion of the photograph that does the same there. Two motions done one after the other on the paper correspond to the two done one after the other on the photograph. So paper and photograph have the same table. The distance of the two points is twice as large in the photograph.

So the table does not know it. A metre is not in it.

:::try similar
Say this exactly. Let $s$ be a map of the plane to itself, for which all distances are multiplied by the same number $\lambda > 0$. Show that $g \mapsto sgs^{-1}$ carries motions to motions and products to products, and that every motion occurs once as a result.
+++ Ours
First we need that $s$ has an inverse. Different points have a distance that is not $0$, so $s$ carries them to different points. Do $s$ first, and then shrink the plane from the point $(0,0)$ by the factor $\frac1\lambda$. Together this leaves all distances as they are. So it is one of the motions with which we began, and every motion reaches every point. So $s$ reaches every point, too.

Now $s^{-1}$ multiplies distances by $\frac1\lambda$, then $g$ leaves them, and $s$ multiplies them by $\lambda$. So $sgs^{-1}$ is a motion. We have $s(gh)s^{-1} = (sgs^{-1})(shs^{-1})$. And each motion $k$ comes from exactly one, namely from $s^{-1}ks$.
:::

A map $\alpha$ of a group onto itself that is one to one, with $\alpha(gh) = \alpha(g)\alpha(h)$, we call a *renaming* of the group. (The usual word is *automorphism*.) It is what can be done with the letters so that nobody who has only the table notices. What the table knows is changed by no renaming. This gives a way to show that something *cannot* be said: change it, and keep all products.

The map $s$ is called a *similarity*. So the renamings of our group include one for each similarity. Whatever the table knows is true in every enlarged and in every shrunk picture. It cannot know a length. What about comparing two lengths?

:::try equal
Let $P \ne Q$ and $R \ne S$ be points. Say with products that $P$ and $Q$ are as far from each other as $R$ and $S$. Then say that $R$ and $S$ are three times as far from each other as $P$ and $Q$.
+++ A hint
When can one lay one pair on the other?
+++ Ours
They are equally far exactly if there is a motion $g$ with $gPg^{-1} = R$ and $gQg^{-1} = S$.

For three times, go on along the line: $P_2 = QPQ$ is the point behind $Q$, at the same distance, and $P_3 = P_2QP_2$ the next one. So $P$ and $P_3$ are three times as far from each other as $P$ and $Q$. Now compare $P, P_3$ with $R, S$.
:::

So the table knows whether two distances are equal, and whether their ratio is $3$. In the same way it knows every ratio $\frac mn$: one distance taken $n$ times is another one taken $m$ times. It also knows some that are not fractions.

:::try roots
Let $P \ne Q$ again. Say with products that $R$ and $S$ are $\sqrt2$ times as far from each other as $P$ and $Q$. Can you do it with $\sqrt5$? With $\sqrt n$ for every whole number $n \ge 1$?
+++ A hint
Points, lines and right angles are in the dictionary.
+++ Ours
A square with the side $PQ$ has a diagonal that is $\sqrt2$ times as long. So: there is a point $T$ such that the line through $Q$ and $P$ is perpendicular to the line through $Q$ and $T$, and $T$ is as far from $Q$ as $P$ is, and $R, S$ are as far from each other as $P$ and $T$.

A right angle with the short sides $1$ and $2$ gives $\sqrt5$, and with the short sides $\sqrt n$ and $1$ one comes from $\sqrt n$ to $\sqrt{n+1}$. So all can be done, one after the other.
:::

And $\pi$? Or the ratio $1.10100100010000\dots$? Each sentence that we can write is a finite row of signs. It may name the given points and speak of further letters as "some letter" or "every letter", but it may not use a particular other letter of the table by its name. So all sentences can be put in one endless list, one after the other. The ratios cannot. So most ratios have no sentence of their own, and for $\pi$ we have found none. *May the table confuse them?* Is there perhaps a renaming that leaves all fractions and all roots alone and moves $\pi$ a little to the side?

## Between

For this one needs to know something about places on a line. When we halved the angles of a triangle, a word was missing: *inside*. Take the simplest case. Three points $P$, $R$, $Q$ lie on one line. Does $R$ lie between $P$ and $Q$? Points, lines, right angles: where is a "between" in this?

:::piece between
:::

*Pull the point $S$, and look for places from which $P$ and $Q$ are seen at a right angle.* The picture marks the places that you find. Places that lie very near each other share one dot. $R$ is the foot of the perpendicular from $S$. Where does it stand when the angle is a right one?

:::try between
Find a sentence for "$R$ lies between $P$ and $Q$" that uses only words of the dictionary, and prove that it is right.
+++ A hint
Which places of $R$ belong to a right angle at $S$?
+++ Another hint
For the proof let $P = (0,0)$, $Q = (1,0)$, $R = (r, 0)$. How high must $S$ stand above $R$?
+++ Ours
$R$ is a point of the line $PQ$, different from $P$ and $Q$. It lies between them exactly if there is a point $S$, not on this line, such that $SP$ is perpendicular to $SQ$ and $SR$ is perpendicular to $PQ$.

Proof. Let $P = (0, 0)$, $Q = (1, 0)$, $R = (r, 0)$. A point $S$ with $SR \perp PQ$ has the form $(r, h)$. The angle at $S$ is a right one exactly if $r(r - 1) + h^2 = 0$, that is $h^2 = r(1 - r)$. There is an $h \ne 0$ with this property exactly if $r(1 - r) > 0$, that is, if $0 < r < 1$.
:::

:::law Between
Let $P, Q, R$ be three different points on one line. $R$ lies between $P$ and $Q$ exactly if some point $S$ outside the line sees $P$ and $Q$ at a right angle and lies perpendicularly above $R$. So every renaming of the group of the motions of the plane that carries points to points also carries what lies between two points to what lies between their images.
:::

So the right angle knows the order on a line, up to its direction. If one says which of two points comes first, all is fixed. The order comes in through a square: *a number is positive exactly if it is a square of a number other than $0$*. Look at this sentence once more, for everything that follows hangs on it. It speaks of an order, "positive", and says it with a multiplication.

:::answer 1
A length is lost, equal lengths are not, and neither are $\sqrt2$ and "between". **What can be found again if only the group is left?** Make a guess: is there anything lost besides the size?
:::

# Only the size
@ Can a renaming be stranger than an enlargement?

Let $\alpha$ be any renaming of the group of the motions of the plane. We know nothing of it. We do not suppose that it is continuous, or that it comes from a map of the paper. It is a rearrangement of letters that keeps the products, and that is all.

But we have the dictionary. The letters for points and lines are the $s \ne 1$ with $s^2 = 1$. Among these, the letters for lines are the ones that commute with a copy different from themselves. All this is kept by $\alpha$. So $\alpha$ carries lines to lines and points to points. Let $\varphi(P)$ be the point to which $P$ is carried. So we do have a map of the paper, whether we wanted one or not. Keep the two apart: $\alpha$ moves letters, and $\varphi$ moves points.

:::try keeps
Which properties does $\varphi$ have? Make a list.
+++ Ours
It is a map of the plane onto itself, one to one. It carries the points of a line $a$ to the points of the line $\alpha(a)$, perpendicular lines to perpendicular ones, midpoints to midpoints, equal distances to equal distances, and what lies between two points to what lies between their images. For all these are sentences about products.
:::

:::law Only the size
Every renaming of the group of the motions of the plane has the form $g \mapsto sgs^{-1}$, with one similarity $s$. So the table has forgotten nothing except how large the paper is, and where it lies.
:::

Let us prove it. The idea is to lay the image back on the original, as well as one can, and then to show that there is no room left.

:::try layback
Let $O = (0,0)$, $E = (1, 0)$, $F = (0, 1)$. Show that there is a similarity $s$ that carries $O$, $E$, $F$ to $\varphi(O)$, $\varphi(E)$, $\varphi(F)$.
+++ A hint
Which properties of the triangle $OEF$ are in the list?
+++ Ours
The triangle has a right angle at $O$, and $E$ and $F$ are equally far from $O$. So the images $\varphi(E)$ and $\varphi(F)$ are equally far from $\varphi(O)$, and the angle there is a right one. Such a triangle is like $OEF$, only larger or smaller, and moved and perhaps reflected. So there is a similarity that carries the one to the other.
:::

Now let $\beta(g) = s^{-1}\alpha(g)s$. This is again a renaming, first $\alpha$ and then the one that belongs to $s^{-1}$. Its map of the paper is $\psi = s^{-1}\varphi$, and it leaves $O$, $E$ and $F$ where they are. If we can show that $\beta$ changes nothing at all, we have $\alpha(g) = sgs^{-1}$, and that was the claim.

$\psi$ carries the line $OE$ to itself. So a third map appears, a map $f$ of the *numbers* on this line, with $\psi(x, 0) = (f(x), 0)$, and $f(0) = 0$, $f(1) = 1$.

:::try room
Show that $f(x) = x$ for all numbers $x$. Begin with $f(2)$ and $f(\frac12)$.
+++ A hint
Midpoints: $f(\frac{x + y}2) = \frac{f(x) + f(y)}2$. Which $x$ can you reach from $0$ and $1$?
+++ Another hint
Take $y = 0$, and then you get $f(x + y) = f(x) + f(y)$. For the numbers that are not fractions use "between".
+++ Ours
Midpoints go to midpoints, so $f(\frac{x+y}2) = \frac{f(x) + f(y)}2$. With $y = 0$ it follows that $f(\frac x2) = \frac{f(x)}2$, and so $f(x + y) = 2f(\frac{x+y}2) = f(x) + f(y)$. So $f(nx) = nf(x)$ for every whole number $n$, and with $f(1) = 1$ we get $f(\frac mn) = \frac mn$. All fractions stay where they are.

Now let $x$ be any number. If $p < x < q$ with fractions $p$ and $q$, then $f(x)$ lies between $f(p) = p$ and $f(q) = q$. This is so for all fractions on both sides of $x$. There are fractions as near to $x$ as one likes. So $f(x) = x$.
:::

Here it is decided what happens to $\pi$. We have no sentence for it. But it lies between fractions, and they do not move.

:::piece caught
:::

*Somebody claims that $f$ moves $\pi$ a little.* The two ends stay where they are, and so does their midpoint. Say in which half $\pi$ lies, and $f(\pi)$ must lie in the same half. How much room is left after ten steps?

:::try finish
Finish the proof.
+++ A hint
How does one find the point $(x, y)$ with right angles, if one knows $(x, 0)$ and $(0, y)$?
+++ Ours
The points $(0, y)$ stay where they are for the same reason, with $F$ in place of $E$. The point $(x, y)$ is the common point of the line through $(x, 0)$ that is perpendicular to $OE$ and the line through $(0, y)$ that is perpendicular to $OF$. Both lines are carried to themselves. So $(x, y)$ stays where it is.

So $\beta$ leaves all points alone. Now take any motion $g$. It carries a point $P$ to the point $gPg^{-1}$, and $\beta(g)$ carries $P$ to $\beta(g)P\beta(g)^{-1} = \beta(gPg^{-1}) = gPg^{-1}$. So $\beta(g)$ and $g$ do the same with every point, and $\beta(g) = g$.
:::

We allowed every rearrangement of the letters, however wild, and nothing is possible but to enlarge the paper, to push it, to turn it, or to turn it over. Nobody had said that the renaming should be continuous. *The group knew it by itself.*

:::try howmany
Can two different similarities give the same renaming?
+++ Ours
No. If $sgs^{-1} = tgt^{-1}$ for all motions $g$, then $t^{-1}s$ commutes with all $g$, also with all half turns. $rPr^{-1} = P$ says that $r$ carries the point $P$ to itself. So $t^{-1}s$ leaves all points alone, and $s = t$.
:::

The proof used that there are fractions near every number, and that every positive number has a root. *What if some of the numbers are missing?*

# The other plane
@ What if the paper has gaps?

On a real sheet of paper nobody can mark all points. Let us take only those whose coordinates are both fractions. Between any two of them there are infinitely many more, and with the naked eye one sees no gap. But there are gaps everywhere. The circle around $(0,0)$ through $(1, 1)$ crosses the first axis at a place where there is no point, because $\sqrt2$ is missing.

The motions of this paper are the motions of the plane that carry it to itself. Is the dictionary right here, too? For this the letters other than "nothing" that are nothing after two times must be exactly the half turns about points *of this paper* and the reflections in lines through two points *of this paper*.

:::try smallpaper
Show that this is so. Show also that a motion of this paper carries one pair of its points to another whenever the two pairs are equally far apart.
+++ A hint
Write a motion as $v \mapsto Av + b$, with a matrix $A$. Where does it carry $(0,0)$, $(1,0)$ and $(0,1)$?
+++ Another hint
If $s$ is a reflection, then the midpoint of $v$ and $s(v)$ lies on its line.
+++ Ours
A motion $v \mapsto Av + b$ that carries the paper to itself carries $(0,0)$, $(1,0)$, $(0,1)$ to points with fractions. So all numbers in $A$ and $b$ are fractions. Conversely, if they are fractions, the motion carries the paper into itself, and so does its inverse.

*Points.* The half turn about $P$ is $v \mapsto 2P - v$. Its numbers are fractions exactly if $P$ is a point of the paper.

*Lines.* Let a reflection $s$ carry the paper to itself. The midpoints of $v$ and $s(v)$, for $v = (0,0), (1,0), (0,1)$, are points of the paper on the line of $s$. They are not all the same point, for then $s$ would be the half turn about it. So the line goes through two points of the paper. Conversely let a line go through $P$ and $P + u$, both on the paper. The reflection in it carries $P + v$ to $P + 2\frac{\langle u, v \rangle}{\langle u, u \rangle}u - v$, and these numbers are fractions.

*Which is which.* The quarter turn about a point $P$ of the paper has fractions as its numbers. So each line has a perpendicular copy, and it commutes with it. Two different points never commute, as before. Lines that meet do so at a point of the paper, since one calculates it with fractions.

*Equal distances.* Let $P, Q$ and $R, S$ be equally far apart. The shift by $R - P$ carries $P$ to $R$ and $Q$ to some $Q'$. If $Q' = S$, we are done. If not, then $R$ is equally far from $Q'$ and $S$. The line through $R$ that is perpendicular to $S - Q'$ is a line of the paper, and the reflection in it leaves $R$ alone and carries $Q'$ to $S$.
:::

We have only added, subtracted, multiplied and divided. So the same is true for every other supply of numbers in which one can do this.

:::try fractions
Now not every positive number has a root. Does the group of this paper forget more than the size? Guess first. Then go through the proof for the whole plane, step by step.
+++ A hint
For which numbers $x$ was "between" needed?
+++ Ours
It forgets nothing more. Lines, points, midpoints, right angles and equal distances are kept as before. The images of $O$, $E$, $F$ are points of the paper. If $\varphi(E) - \varphi(O) = (c, d)$, then $\varphi(F) - \varphi(O)$ is $(-d, c)$ or $(d, -c)$, so the similarity $s$ has fractions as coefficients and carries the paper to itself. After it, midpoints give $f(x) = x$ for all fractions, *and there are no other numbers*. "Between" is not even needed. The last step is the same as before.
:::

So gaps alone do no harm. Now let us fill some of them. We allow all numbers $a + b\sqrt2$ with fractions $a$ and $b$. They can be added, subtracted, multiplied and divided, and one stays among them, because $\frac1{a + b\sqrt2} = \frac{a - b\sqrt2}{a^2 - 2b^2}$. The new paper consists of the points $(x, y)$ whose coordinates are both such numbers. It contains the last paper, and it fills some of its gaps. The dictionary is right again, for the same reasons.

:::try more
The new paper contains the last one and fills some of its gaps. Will its group remember more, less, or the same? Guess, and give a reason.
+++ Ours
The paper with the fractions has already forgotten nothing but its size, so more is not possible. "The same" seems a safe guess, for why should new points harm the old ones? The next picture decides.
:::

Change the sign of $\sqrt2$ everywhere:
$$\sigma(a + b\sqrt2) = a - b\sqrt2 .$$

:::piece other
:::

*On the left is the paper, on the right the same points after the change of the sign.* Move the point $C$ by steps of $1$ and of $\sqrt2$. The line through $A$ and $B$, the right angle and the midpoint are drawn on both sides from the points on their side. Do they fit? (If $C$ comes to lie on the line through $A$ and $B$, it is its own foot, and there is no right angle to be drawn.)

:::try sigma
Show that $\sigma(x + y) = \sigma(x) + \sigma(y)$ and $\sigma(xy) = \sigma(x)\sigma(y)$. Let $\Sigma$ be the map $(x, y) \mapsto (\sigma(x), \sigma(y))$ of the paper. Why does it carry lines to lines, right angles to right angles and equal distances to equal distances? Why does it give a renaming of the group?
+++ A hint
How does one calculate whether three points lie on one line? Whether an angle is a right one?
+++ Ours
For the sum it is clear. For the product, $(a + b\sqrt2)(c + d\sqrt2) = ac + 2bd + (ad + bc)\sqrt2$. If one changes the signs of $b$ and $d$, then $ac + 2bd$ stays, and $ad + bc$ changes its sign.

Now each property is an equation in the coordinates, in which numbers of our kind are added and multiplied. Three points lie on a line if $(x_2 - x_1)(y_3 - y_1) = (x_3 - x_1)(y_2 - y_1)$. An angle is a right one if a sum of two products is $0$. Two distances are equal if the sums of two squares are equal. If one applies $\sigma$ to both sides, the equation is right again, and it says the same of the new points.

So for a motion $g$ of the paper $\Sigma g\Sigma^{-1}$ is a map of the paper that keeps equal distances. In formulas, if $g$ carries $v$ to $Av + b$, with a matrix $A$, then $\Sigma g\Sigma^{-1}$ carries $v$ to $\sigma(A)v + \sigma(b)$, and with $A^TA = 1$ we have $\sigma(A)^T\sigma(A) = 1$. So it is a motion. Products go to products.
:::

And this is no similarity! The points $(1, 0)$ and $(\sqrt2, 0)$ go to $(1, 0)$ and $(-\sqrt2, 0)$. The number $\sqrt2 - 1$ is small, and $\sigma$ makes $-\sqrt2 - 1$ of it. Its powers $(\sqrt2 - 1)^n$ come as near to $0$ as one likes, and their images run away beyond all bounds. *The map $\Sigma$ tears the paper to pieces everywhere, and every line stays a line and every right angle a right angle.*

:::try where
Our proof showed that this cannot happen. Which step is wrong for the new paper?
+++ A hint
$\sigma$ leaves all fractions where they are, and midpoints go to midpoints. What is left of the proof?
+++ Another hint
Let $P = (0, 0)$, $Q = (1, 0)$ and $R = (r, 0)$ with $r = \sqrt2 - 1$. Look for the point $S$.
+++ Ours
It is the law on "between". One needs a point $S = (r, h)$ with $h^2 = r(1 - r)$, and on the new paper this point is often missing. For $r = \sqrt2 - 1$ we would need $h^2 = (\sqrt2 - 1)(2 - \sqrt2) = 3\sqrt2 - 4$. If $h$ were a number of our kind, then $\sigma(h)^2 = \sigma(3\sqrt2 - 4) = -3\sqrt2 - 4$ would be negative, and that cannot be.

A positive number need not be a square here, so our sentence for "between" is no longer right. And no other sentence can take its place, for $\Sigma$ keeps every sentence about products and does not keep "between".
:::

The paper with fractions forgets only its size, the paper with $\sqrt2$ forgets much more, and the whole plane again only its size. So the gaps do not decide it. What decides is whether *the numbers themselves* can be renamed so that sums and products are kept. The fractions cannot: $1$ stays, and with it everything. The numbers $a + b\sqrt2$ can, because nothing in their sums and products distinguishes $\sqrt2$ from $-\sqrt2$. In the full plane this is distinguished: $\sqrt2$ is a square there, and $-\sqrt2$ is not.

And nothing else can make such a freedom. A map of the paper onto itself that is one to one and carries every line onto a line is affine, up to a renaming of the numbers. The reading that follows shows this. An affine map that also keeps right angles is a similarity: the images of the vectors $(1,0)$ and $(0,1)$ are perpendicular, and so are those of $(1,1)$ and $(1,-1)$, so the first two are equally long.

:::read R:dev.geo.affine.lines.where-did-it-go | Must a map that keeps straight lines be linear?
There one asks less of a map that is one to one and onto: only that lines go to lines, and nothing about right angles. The answer shows that every freedom beyond the affine maps comes from a renaming of the numbers.
:::

## The pentagon

Somebody marks the five corners of a regular pentagon and does not say which are neighbours. In the whole plane one can find out. On a paper with the right numbers this is different.

First we need an equation. Let $\theta$ be $72°$ or $144°$. The five arrows of length one at the angles $0, \theta, 2\theta, 3\theta, 4\theta$ point to the corners of a regular pentagon, so their sum is $0$. The first coordinates give $1 + 2\cos\theta + 2\cos 2\theta = 0$. With $c = 2\cos\theta$ we have $2\cos 2\theta = c^2 - 2$, and so $c^2 + c = 1$. The square of $2\sin\theta$ is $4 - c^2 = 3 + c$. So the number $z = 2\sin\theta$ satisfies $c = z^2 - 3$ and $(z^2 - 3)^2 + (z^2 - 3) = 1$, that is
$$z^4 = 5z^2 - 5 .$$

Let $w = 2\sin 72°$. Take all numbers that one can make from $1$ and $w$ by adding, subtracting, multiplying and dividing. Each of them can be written as $a + bw + cw^2 + dw^3$ with fractions $a, b, c, d$, in one way only, because $w^4 = 5w^2 - 5$ and $w$ satisfies no equation of smaller degree with fractions as coefficients (Eisenstein's criterion with the prime $5$). For sums and products this is clear, since $w^4$ can be replaced each time. It holds for quotients too. Let $V$ be the set of all these $a + bw + cw^2 + dw^3$, and let $u \ne 0$ be in $V$. Multiplication by $u$ carries $V$ into $V$ and only $0$ to $0$. As $V$ has the dimension four over the fractions, every number in $V$ is reached, and so is $1$. So $\frac1u$ is in $V$. As we have seen, $\cos 72° = \frac{w^2 - 3}2$. So the paper with these numbers contains the pentagon with the corners
$$C_k = (\cos 72°k, \sin 72°k), \quad k = 0, 1, 2, 3, 4 .$$

:::try star
As we have seen, the number $w' = 2\sin 144°$ satisfies the same equation as $w$. So the rule that puts $w'$ in place of $w$ everywhere respects sums and products. (a) Show that $w'$ is one of our numbers, and that the rule reaches every number exactly once. (b) Show that it carries the corner $C_k$ to $C_{2k}$. (Count modulo $5$.)
+++ A hint
For (a) use $\sin 2t = 2\sin t\cos t$. For (b) begin with $C_1$. What does $2\cos 72° = w^2 - 3$ become? The number $c = 2\cos 144°$ satisfies $c^2 = 1 - c$.
+++ Another hint
$C_k$ comes from $C_0$, if one turns $k$ times by $72°$. The turn has a matrix.
+++ Ours
(a) $w' = 2\sin 144° = 4\sin 72°\cos 72° = w(w^2 - 3)$. The rule carries $a + bw + cw^2 + dw^3$ to $a + bw' + cw'^2 + dw'^3$. As $w'$ satisfies no equation of smaller degree either, the numbers $1, w', w'^2, w'^3$ are independent over the fractions. All our numbers are made with fractions from four of them, so these four make all numbers, and each in one way.

(b) $2\cos 72° = w^2 - 3$ goes to $w'^2 - 3 = 4\sin^2 144° - 3 = 1 - 4\cos^2 144°$. With $c = 2\cos 144° = -1.618\dots$, which satisfies $c^2 = 1 - c$, this is $1 - c^2 = c$. So $\cos 72°$ goes to $\cos 144°$, and $\sin 72°$ goes to $\sin 144°$. So $C_1$ goes to $C_2$, and the matrix of the turn by $72°$ goes to the matrix of the turn by $144°$. As products go to products, the $k$-th power of the one goes to the $k$-th power of the other. So $C_k$ goes to $C_{2k}$.
:::

So this map of the paper carries $C_0, C_1, C_2, C_3, C_4$ to $C_0, C_2, C_4, C_1, C_3$. Join on the right the images of neighbouring corners by new straight lines, and you see a *star*.

:::piece star
:::

*All corners of the polygon are carried, and the images of neighbouring corners are joined again.* The inner points of a side do not all go to points of the new side. For example let $t = w^2 - 3 = 2\cos 72°$. It lies between $0$ and $1$, so $(1 - t)C_0 + tC_1$ is an inner point of the side from $C_0$ to $C_1$. But $t$ goes to $2\cos 144°$, which is negative, so the image of this point lies outside the new side from $C_0$ to $C_2$. So by a figure we mean here only its corners, and which of them are joined. On *this* paper nobody can say with lines, right angles and equal distances which of the two figures is the pentagon and which is the star. Whatever one proves with these words for the one is true for the other. In the whole plane one can say it, for there one has "between". (For seven and nine corners it is the same on the paper made from the coordinates of their corners. We do not prove it here.)

:::try transfer
In a regular pentagon let $q$ be the square of the ratio of a diagonal to a side. It is $q = \frac{3 + \sqrt5}2$. (In a circle with the radius $1$ the side is $2\sin 36°$ and the diagonal $2\sin 72° = 4\sin 36°\cos 36°$. So $q = 4\cos^2 36° = 2 + 2\cos 72°$, and $2\cos 72°$ is the positive root of $c^2 + c = 1$.) What is the square of this ratio in the star, whose "sides" are the diagonals of the pentagon and whose "diagonals" are its sides? What does the change of the paper do with $\sqrt5$, and what follows for $q$?
+++ Ours
In the star the roles are exchanged, so the ratio of the squares is $\frac1q$. The change of the paper carries the pairs of neighbouring corners of the pentagon to those of the star, and the other pairs to the other pairs. So it carries $q$ to $\frac1q$. As $\sqrt5$ is a root of $x^2 = 5$, it goes to $\sqrt5$ or $-\sqrt5$. As $q > 1$, we have $\frac1q \ne q$, so it goes to $-\sqrt5$. So
$$\frac1q = \frac{3 - \sqrt5}2 .$$
Indeed $\frac{3 + \sqrt5}2 \cdot \frac{3 - \sqrt5}2 = 1$. Nobody had to calculate this.
:::

:::read R:dev.grp.portrait.star-polygons.every-second-corner | Can the group of the pentagon tell the pentagon from the star?
The same confusion with nothing but five points and the ten motions that keep them.
:::

:::answer 2
The whole plane forgets only its size, and so does the paper with the fractions. The paper with $\sqrt2$ forgets also what is near and what is between. **What can be found again if only the group is left?** What does it depend on?
:::

# One point
@ What if one point is held fast?

Put a pin through the paper. Now only those motions are left that leave the point $O$ under the pin where it is: the turns about $O$ and the reflections in the lines through $O$. The group has become much smaller. What does it still know?

Reflections are lines through $O$. Perpendicular lines commute. The product of two is the turn by twice their angle. So it might seem that angles are known.

:::try fifth
What can the products say about a turn by $72°$? Can they tell it from a turn by $144°$? From a turn by $90°$?
+++ Ours
It is nothing after five repetitions and not before. So it differs from the turn by $90°$, which is nothing after four. The turn by $144°$ is also nothing after five repetitions and not before. Whether some longer sentence about products separates the two is not decided by this.
:::

We measure turns in full turns. So the turn by $x$ is the same as the turn by $x + 1$, and the numbers $x$ count only up to whole numbers. Two turns done one after the other: the numbers are added. But they can no longer be multiplied. For $0$ and $1$ give the same turn, while $0 \cdot \frac12$ and $1 \cdot \frac12$ do not.

:::piece dials
:::

*Two pointers, two turns, and each step does both of them once more.* Look at each pointer for itself, and ask after each step only this: is it home, or is it not? For which pairs do the two answers differ at some step?

:::try hold
Let $f$ be a map of the real numbers onto themselves, one to one, with $f(x + y) = f(x) + f(y)$ and $f(1) = 1$ or $f(1) = -1$. Show that the rule "turn by $x$ goes to turn by $f(x)$" is a renaming of the group of the turns about $O$. How can one extend it to the reflections?
+++ A hint
When do $x$ and $y$ give the same turn? For the reflections let one line $a$ stay where it is. Every other reflection is a turn times $a$.
+++ Ours
$x$ and $y$ give the same turn exactly if $x - y$ is a whole number $n$. As $f(n) = nf(1) = \pm n$, and as $f$ is one to one, this is so exactly if $f(x) - f(y)$ is a whole number. So the rule makes sense and is one to one, and it respects sums.

Let $r_x$ be the turn by $x$. Every reflection is $r_xa$ with one $r_x$, and $ar_xa = r_{-x}$. We let $r_xa$ go to $r_{f(x)}a$. All products can be calculated from $r_xr_y = r_{x+y}$, $a^2 = 1$ and $ar_x = r_{-x}a$, and these rules are respected, because $f(-x) = -f(x)$. Every turn is reached, and so is every reflection, because $f$ is a map onto all numbers.
:::

And there are wild maps $f$ of this kind. The numbers $1$, $\sqrt2$, $\sqrt3$ are independent in this sense: $a + b\sqrt2 + c\sqrt3 = 0$ with fractions $a, b, c$ holds only for $a = b = c = 0$. For $\sqrt3$ is not of the form $a + b\sqrt2$ with fractions, as we shall calculate in one of the last problems, and $\sqrt2$ is no fraction. Let us call a set of real numbers *independent* if no finitely many of them satisfy such an equation, except with all fractions $0$. There is an independent set that contains $1$, $\sqrt2$, $\sqrt3$ and to which no further number can be added. This is not shown by a calculation. It is one of the places in mathematics where infinitely many choices are made at once, by the *axiom of choice*. These are our chosen numbers. Then every real number is a sum of finitely many of them times fractions, for otherwise it could be added. And it is so in one way only, because they are independent. Now let $f$ exchange $\sqrt2$ and $\sqrt3$ and leave $1$ and all other chosen numbers as they are. *So nobody who has only the products can tell the turn by $\sqrt2$ full turns from the turn by $\sqrt3$ full turns.*

:::try fifths
Find a renaming of the group of the pinned paper that carries the fifth of a turn to two fifths. The chosen numbers will help, with $1$ among them.
+++ A hint
Doubling is almost what we want. Why is $x \mapsto 2x$ no renaming of the turns?
+++ Another hint
Double only what belongs to the $5$. It is $\frac7{15} = \frac23 - \frac15$. Can every fraction be split like this?
+++ Ours
If one doubles all turns, the half turn goes to nothing. So we double only a part.

Every number $x$ is a fraction $r$ plus a sum $v$ of fractions times chosen numbers other than $1$. And every fraction can be written as $r = \frac u{5^k} + \frac mn$, where $5$ does not divide $n$. For let $5^kn$ be the denominator of $r$. We look for whole numbers $u$ and $m$ such that $un + m5^k$ is the numerator. Here a small fact helps. *If the whole numbers $A$ and $B > 0$ have no common prime factor, the multiples $0, A, 2A, \dots, (B-1)A$ leave all different remainders when divided by $B$.* For if $B$ divides $(i - j)A$, it divides $i - j$. These are $B$ remainders, so every remainder occurs. So some $un$ leaves the same remainder as the numerator when divided by $5^k$, and the rest is a multiple $m5^k$. Up to whole numbers there is only one way to do this. For if $\frac u{5^k} + \frac mn$ is a whole number, then $\frac u{5^k}$ has a denominator that divides $n$, so both parts are whole numbers.

Our rule carries the turn by $\frac u{5^k} + \frac mn + v$ to the turn by $2\frac u{5^k} + \frac mn + v$. It respects sums. If the result is a whole number, then $v = 0$, and by what we have just seen $2\frac u{5^k}$ and $\frac mn$ are whole numbers. Since $5^k$ is odd, $\frac u{5^k}$ is one, too. So only nothing goes to nothing, and the rule is one to one. Every turn is reached, because $\frac u{5^k}$ is up to a whole number the double of $\frac{5^k + 1}2 \cdot \frac u{5^k}$. And $\frac15$ goes to $\frac25$.

It can be extended to the reflections as before, because $-x$ goes to minus the image of $x$.
:::

:::try single
Now take any two turns about $O$ that are nothing for the first time after the same number of repetitions, or both never. Show that some renaming of the group of the pinned paper carries the one to the other.
+++ A hint
If they are never nothing, they belong to numbers $x$ and $y$ that are no fractions. Then $1$ and $x$ are independent, and one may choose the other numbers so that they suit.
+++ Another hint
If both are nothing for the first time after $n$ times, they are the turns by $\frac an$ and $\frac bn$, with $a$ and $b$ prime to $n$. Multiply by a suitable $d$ what belongs to the prime factors of $n$, as we did with the $5$.
+++ Ours
*Never nothing.* Let $x$ and $y$ be the numbers. Suppose first that $1, x, y$ are independent. Choose the numbers so that these three are among them, and exchange $x$ and $y$. If they are not independent, then $y = px + q$ with fractions $p$ and $q$, and $p \ne 0$, since $y$ is no fraction. Choose the numbers so that $1$ and $x$ are among them. Let $f$ carry $x$ to $px + q$ and leave the other chosen numbers where they are. This map respects sums. It is one to one and reaches every number, since $x$ comes from $\frac{x - q}p$. In both cases $f(1) = 1$, and $f$ gives a renaming.

*Nothing for the first time after $n$ times.* As $a$ is prime to $n$, by the small fact in the last solution there is a $d$ such that $da - b$ is divisible by $n$. A prime factor of $d$ and $n$ would also divide $b$, so $d$ is prime to $n$. Every fraction is a sum $r = s + t$ in which the denominator of $s$ has only prime factors of $n$ and that of $t$ has none of them, and up to whole numbers there is only one way to do this, as before. The rule that carries the turn by $s + t + v$ to the turn by $ds + t + v$ respects sums. If $ds$ is a whole number, then so is $s$, because $d$ is prime to its denominator. So the rule is one to one. If $N$ is the denominator of $s$, then $d$ is prime to $N$, and by the same fact there is a $d'$ with $dd' - 1$ divisible by $N$, and then $s$ is up to a whole number the image of $d's$. So every turn is reached. And $\frac an$ goes to $\frac{da}n$, which is $\frac bn$ up to a whole number. The extension to the reflections is the same as before.
:::

So the table of the pinned paper has forgotten nearly everything. It still knows that two lines are perpendicular, and that two angles are equal. But of a *single* turn it knows only after how many repetitions it is nothing for the first time, if this ever happens. It does not know what is a large turn and what is a small one.

*The whole plane has forgotten almost nothing, one point of it almost everything.* The points hold each other fast.

## One point in space

Let us try the same in space. A ball is fixed at its centre $O$. We look only at the turns about all axes through $O$. (There are further motions that leave $O$ where it is, those that make a mirror image of the ball. We leave them all out. The turns will be enough.) Again there is only one point, and no distance that one could compare. One expects that a lot is forgotten here, too.

The pinned paper is even contained in it, once for each axis. Take the turns of the ball that carry one axis to itself. They are the turns about this axis, and the half turns about the axes perpendicular to it. In the plane perpendicular to the axis, the former do what the turns of the pinned paper do, and the latter are the reflections. So this part of the group is the group of the pinned paper, which has forgotten nearly everything.

:::try ballwords
Find the axes through $O$ in the group of the turns of a ball. How does one see that two axes are perpendicular? That three axes lie in one plane?
+++ A hint
Half turns.
+++ Ours
A turn that is nothing after two times, and is not nothing, is a half turn, and it belongs to exactly one axis. So axes are the elements $s \ne 1$ with $s^2 = 1$.

$sts^{-1}$ is the half turn about the axis to which $s$ carries that of $t$. A half turn carries another axis to itself exactly if this is perpendicular to its own. So two different axes are perpendicular exactly if the half turns commute.

Three axes lie in one plane exactly if there is an axis that is perpendicular to all three.
:::

So here, too, there are points and lines of a kind: the axes, and the planes through $O$. And now something unexpected happens.

:::law The ball remembers everything
Every renaming of the group of the turns of a ball has the form $g \mapsto sgs^{-1}$, where $s$ is itself a turn of the ball. So it is only another view of the same ball.
:::

:::try ballprep
Let $\alpha$ be a renaming and $\varphi$ its map of the axes. We write $[x, y, z]$ for the axis through the point $(x, y, z)$. Show that after a turn of the ball one may suppose that $\varphi$ leaves the axes $[1,0,0]$, $[0,1,0]$, $[0,0,1]$, $[1,1,0]$ and $[1,0,1]$ where they are, and that then $[0, 1, -1]$ stays as well.
+++ A hint
How can one describe $[1, 1, 0]$ by half turns that exchange two of the first three axes?
+++ Another hint
For the last one find two planes in which $[0, 1, -1]$ lies.
+++ Ours
The first three axes are perpendicular to each other, and so are their images. Some turn carries the images back.

The half turn about $[1,1,0]$ is perpendicular to $[0,0,1]$ and exchanges $[1,0,0]$ and $[0,1,0]$. Only one other axis does both, $[1,-1,0]$. So $[1,1,0]$ goes to itself or to $[1,-1,0]$. In the second case we do the half turn about $[0,1,0]$ afterwards. It carries $[1,-1,0]$ to $[1,1,0]$ and leaves the first three axes alone. In the same way $[1,0,1]$ goes to itself or to $[1,0,-1]$, and here the half turn about $[0,0,1]$ helps, which also leaves $[1,1,0]$ alone.

The axis $[0,1,-1]$ lies in the plane of $[0,1,0]$ and $[0,0,1]$ and in the plane of $[1,1,0]$ and $[1,0,1]$. These are different planes, so it is the only one, and it stays where it is.
:::

:::piece ball
:::

*On the left are five axes, on the right the axes to which a renaming carries them, after the first three have been laid back.* Only the half turns about axis 2 and axis 3 are allowed now. Can you bring the last two home? When all five are home, the sixth follows, and you can move the number $x$.

The axis $[1, x, 0]$ lies in the plane of the first two, and is not the second. So its image has the form $[1, f(x), 0]$, with a map $f$ of the numbers, and $f(0) = 0$, $f(1) = 1$. The half turn about $[0,1,-1]$ carries $[1,x,0]$ to $[1,0,x]$. It stays, so $[1,0,x]$ goes to $[1,0,f(x)]$ with the same $f$.

So a renaming of the ball, too, has become a map of the numbers. Which numbers can a ball calculate with?

:::piece reckon
:::

*Choose $x$ and $x'$, and move $y'$ until the two axes are perpendicular.* Each success is written down. Begin with $x = 2$, $x' = 1$, then take $x = 2$, $x' = -1.5$. By which rule does $y'$ come from the other two?

:::try ballnumbers
Show that $[1, x, y]$ goes to $[1, f(x), f(y)]$. Then use a right angle, to show that $f(xy) = f(x)f(y)$ and $f(x + y) = f(x) + f(y)$.
+++ A hint
$[1, x, y]$ and $[1, x', y']$ are perpendicular exactly if $1 + xx' + yy' = 0$.
+++ Another hint
Take $y = 1$ and $y' = -1 - xx'$. What do you get for $x' = 0$, and what for $x = 1$?
+++ Ours
$[1, x, y]$ lies in the plane of $[1, x, 0]$ and $[0,0,1]$ and in the plane of $[1, 0, y]$ and $[0,1,0]$, and it is the only axis in both. So it goes to $[1, f(x), f(y)]$.

So $1 + xx' + yy' = 0$ always gives $1 + f(x)f(x') + f(y)f(y') = 0$. With $y = 1$, $y' = -1 - xx'$ this is
$$f(-1 - xx') = -1 - f(x)f(x') .$$
For $x = 1$ it says $f(-1 - x') = -1 - f(x')$. Put $xx'$ in place of $x'$ in this. Then $f(-1 - xx') = -1 - f(xx')$. Compare the two: $f(xx') = f(x)f(x')$.

For $x' = 0$ we get $f(-1) = -1$. So $f(-x) = -f(x)$ by the product. Then $f(1 + x) = -f(-1 - x) = 1 + f(x)$. And for $x \ne 0$ we have $f(x + y) = f(x)f(1 + \frac yx) = f(x)(1 + f(\frac yx)) = f(x) + f(y)$.
:::

The sum has come from the product and one right angle. Now the old sentence helps: a positive number is a square.

:::try balldone
Finish the proof of the law.
+++ A hint
If $x > 0$, then $x = z^2$. What is $f(x)$?
+++ Ours
$f(z^2) = f(z)^2$, so $f$ carries positive numbers to numbers that are not negative. They are not $0$, since $f$ is one to one. So if $x < y$, then $f(y) - f(x) = f(y - x) > 0$, and $f$ keeps the order. As $f$ respects sums and $f(1) = 1$, all fractions stay. So $f(x) = x$ for all $x$, as before, because the fractions hold every number fast.

So the axes $[1, x, y]$ stay where they are. The other axes lie in the plane that is perpendicular to $[1,0,0]$. Each $[0, y, z]$ of them is the common axis of this plane and of the plane of $[1, 0, 0]$ and $[1, y, z]$, so it stays, too. So all half turns stay. Every turn of the ball is a product of two half turns, about two axes that are perpendicular to its own and form half its angle. So every turn stays where it is.
:::

Here there was no size to lose. A larger ball with the same centre has the same turns. So the table cannot say how large the ball is, but the turns alone never could. *The group of the ball knows every angle between two axes, and how far each turn goes, up to its direction.* On the pinned paper $72°$ and $144°$ could not be told apart. As turns of a ball they can, although each axis for itself has the same turns as the pinned paper has. A wild renaming of one pinned paper cannot be extended to the whole ball. What makes the difference is that the axes can be compared with each other.

:::found
Points and lines stand in the group as the elements that are nothing if they are done twice, but not once. Two different lines are at a right angle exactly if they commute. The right angle brings in the square, the square brings in the order, and the order holds every number fast. Then only the size can be lost. Where the numbers themselves can be renamed, the group confuses near and far, and on one such paper even the pentagon with its star. Where there is only one centre in the plane, the numbers of the turns can only be added and not multiplied, and it forgets nearly every angle.
:::

# Your turn
@ What does this group know?

In each of the problems a group is given, and its points are gone. Where are they?

## Four problems

:::try dimension
There is a space with $n$ dimensions for every whole number $n \ge 1$, and each has its group of motions. Show that no two of these groups have the same table. *The group remembers the dimension.*
+++ A hint
In the plane there are three elements $1 \ne s$ with $s^2 = 1$ that commute with each other: two perpendicular lines and their common point. Can there be more?
+++ Another hint
Finitely many motions that commute and are nothing after two times have a common point that they all leave alone. Take it as the zero point. Then they are matrices.
+++ Ours
How many elements $s \ne 1$ with $s^2 = 1$ can there be, such that any two of them commute?

*Motions are matrices with a shift.* Let a motion $s$ leave the zero point alone. It keeps the lengths of $v$, $w$ and $v - w$, so it keeps the product $\langle v, w \rangle$. It carries the coordinate vectors $e_1, \dots, e_n$ to $n$ vectors of length one at right angles, and these are a basis, too. The coordinates of $s(v)$ in this basis are $\langle s(v), s(e_i) \rangle = \langle v, e_i \rangle$, the same as those of $v$ in the old one. So $s$ is linear. Every other motion is such a map followed by a shift. So motions carry the mean of some points to the mean of their images.

*A common point.* Let there be finitely many such elements $s$. All their products are finitely many motions and form a group. The mean of the images of any point under all of them is a point $O$ that they all leave alone. Take $O$ as zero point. Then all are linear.

*A common basis.* Take one of them, $s$. Every $v$ is the sum of $\frac{v + s(v)}2$, which $s$ leaves alone, and $\frac{v - s(v)}2$, which $s$ reverses. A vector $x$ that stays and a vector $y$ that is reversed are perpendicular, since $\langle x, y \rangle = \langle s(x), s(y) \rangle = -\langle x, y \rangle$. So the space splits into two perpendicular parts. Every other element $t$ commutes with $s$, so it carries each part to itself and splits it further in the same way. In the end there are perpendicular parts, on each of which every element is $1$ or $-1$. Take in each part a basis of vectors of length one at right angles. In all these vectors together, all elements have only $1$ and $-1$ on the diagonal and $0$ elsewhere.
 There are $2^n$ such matrices, and one of them is $1$. So the greatest number is $2^n - 1$, and it is reached. (There cannot be infinitely many either, because then one could take $2^n$ of them.)

This number can be read off from the table. For $n = 1, 2, 3, 4$ it is $1, 3, 7, 15$.
:::

:::try stretch
Take the maps $x \mapsto ax + b$ of the real line, with real numbers $a \ne 0$ and $b$. They form a group. Find the points of the line in it. Then show that every renaming of this group has the form $g \mapsto sgs^{-1}$ with an $s$ from the group itself.
+++ A hint
Which of the maps are nothing after two times?
+++ Another hint
One may suppose that the points $0$ and $1$ stay. Half turns give the sums. What gives the products?
+++ Ours
$x \mapsto ax + b$ done twice is $x \mapsto a^2x + ab + b$. This is $x$ for $a = 1, b = 0$, and for $a = -1$ with any $b$. So the elements $s \ne 1$ with $s^2 = 1$ are the half turns $x \mapsto 2p - x$, one for each point $p$. A renaming gives a map $\varphi$ of the points. The group can carry any two different points to $0$ and $1$. So after some $g \mapsto sgs^{-1}$ we may suppose $\varphi(0) = 0$ and $\varphi(1) = 1$.

The midpoint of $p$ and $q$ is the $m$ whose half turn exchanges them. So $\varphi$ respects midpoints and, as before, sums. The maps that leave $0$ alone, that is, commute with its half turn, are $x \mapsto ax$. One of them carries $1$ to $a$. So the renaming carries $x \mapsto ax$ to $x \mapsto \varphi(a)x$. Since $x \mapsto ax$ carries the point $x$ to $ax$, we get $\varphi(ax) = \varphi(a)\varphi(x)$. So $\varphi$ respects sums and products, and as for the ball $\varphi(x) = x$ for all $x$.

So all half turns and all $x \mapsto ax$ stay where they are. Two half turns make every shift. So everything stays.

(If only $a = 1$ and $a = -1$ are allowed, the products are missing, and there are wild renamings, as with the pinned paper.)
:::

:::try triangle
(a) Show that there is no equilateral triangle whose corners have fractions as coordinates. (b) Show the same for the numbers $a + b\sqrt2$. (c) On the paper with the numbers $a + b\sqrt3$ there are equilateral triangles. What does the change of the sign of $\sqrt3$ do with the triangle $(0,0)$, $(1,0)$, $(\frac12, \frac{\sqrt3}2)$? Does it come from a reflection of the paper?
+++ A hint
Let two sides be the vectors $(p, q)$ and $(r, s)$. Calculate the tangent of the angle between them.
+++ Ours
(a) and (b). Let the sides that start at one corner be the vectors $(p, q)$ and $(r, s)$. The angle between them is $60°$. So $pr + qs = \cos 60° \cdot l^2$ and $ps - qr = \pm\sin 60° \cdot l^2$, where $l$ is the length of a side. The second divided by the first is $\pm\sqrt3$. All four numbers are fractions, or of the form $a + b\sqrt2$, so $\sqrt3$ would be of this form, too. But $\sqrt3 = a + b\sqrt2$ gives $3 = a^2 + 2b^2 + 2ab\sqrt2$, so $ab = 0$, and then $3 = a^2$ or $3 = 2b^2$. Neither is possible for fractions.

(c) It becomes the triangle $(0,0)$, $(1,0)$, $(\frac12, -\frac{\sqrt3}2)$, the mirror image in the first axis. But the change of the sign is no reflection of the paper. It leaves all points with fractions as coordinates where they are, also $(0, 1)$, and only the identity among the motions does this. For *this* triangle the two happen to do the same.
:::

:::try network
Let there be $n \ge 3$ things. Their swaps are the shuffles that exchange two of them. Suppose that you have the table of the group of all shuffles of these things, and somebody has marked the swaps in it. Find the things again. Then show that a renaming that carries swaps to swaps is only another view: it has the form $g \mapsto sgs^{-1}$ with a shuffle $s$.
+++ A hint
When do two different swaps not commute? A thing is then a set of swaps.
+++ Another hint
Three swaps, any two of which do not commute, can have one thing in common, or they can be the three swaps of three things. How does one distinguish the cases?
+++ Ours
Two different swaps commute exactly if they have no thing in common. If $s$ and $t$ have one thing in common, say $s = (1\,2)$ and $t = (1\,3)$, then $sts = (2\,3)$ is the third swap of the three things. So a *thing* is a set of swaps such that any two different ones $s, t$ in it do not commute and $sts$ is never in it, and to which no further swap can be added. For let such a set contain $(1\,2)$ and $(1\,3)$. A further swap in it must have a thing in common with both and is not $(2\,3)$. So it goes through $1$. So these sets are the sets $T_i$ of all swaps that move the thing $i$, and there are no others, since a single swap $(1\,2)$ can always be joined by $(1\,3)$.

The swap $(i\,j)$ is the only one in $T_i$ and $T_j$. A renaming that carries swaps to swaps carries the sets $T_i$ to such sets, so it gives a shuffle $s$ of the things, and it carries $(i\,j)$ to $(s(i)\,s(j)) = s(i\,j)s^{-1}$. All shuffles are made of swaps. So it is $g \mapsto sgs^{-1}$ for all of them.

(For $n \ne 6$ [every renaming carries swaps to swaps](A:grp.permutations.aut-of-sn). For $n = 6$ there is one that does not. There the group confuses its things with something else.)
:::

## Still open

**How hard is it to compare two tables?** Two finite groups are given by their tables, each with $n$ letters. Are they the same but for the names? One can choose at most $\log_2 n$ elements from which everything can be made. For as long as something is missing, a further element makes the group of what is reached at least twice as large. Then one tries all images of these few elements in the other group. Each time one works out from the products where all other elements would have to go. One gives up if an element would have to go to two places. Otherwise one checks whether all $n$ elements of the other group are reached and all products are kept. That is at most $n^{\log_2 n}$ attempts, and each needs no more steps than a fixed power of $n$. Nobody knows whether a fixed power of $n$ is enough. In 2023 [Xiaorui Sun](https://arxiv.org/abs/2303.15412) found a faster way for a class of groups that had long been regarded as a main obstacle to a much faster way. The bound for its steps is still larger than any fixed power of $n$. The question itself is open.

**Numbers from a group.** Take all complex numbers that are roots of polynomials with fractions as coefficients, where the coefficients are not all $0$. Take all renamings of this set of numbers that respect sums and products. These renamings form a group. Now take a larger field, made from the fractions and finitely many such numbers, and only those renamings that leave every number *of this field* where it is. They form a smaller group. Jürgen Neukirch and Kôji Uchida showed that [this group still tells which field was taken](https://arxiv.org/abs/1909.08829), up to a renaming of the numbers, if one is also told which of its elements are near each other. (For this one names any finite list of the numbers. The renamings that agree with a given one on the whole list are its neighbours for this list. If one adds more numbers to the list, each neighbour for the longer list was already a neighbour for the old one. Some of the old neighbours may drop out.) Alexander Grothendieck asked for much more. For certain curves even the points with coordinates in the field should be found again in a group that belongs to the curve. This is his *section conjecture*, and [in 2026 it is still open](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.1362/).

:::answer 3
**What can be found again if only the group is left?** Somebody gives you a table of products and says that it comes from a figure. What would you do first, and what would you never ask?
:::

:::ours
Everything that can be said with products, and nothing that a renaming changes. That is much more than one would think, because many things turn out to be products. A point is a half turn, a line is a reflection, two different lines are at a right angle if they may be exchanged in a product.

How much is lost is decided by the renamings. For the plane they are the similarities, and only the size is lost. For the ball nothing is lost that belongs to its turns, and its size never did. What holds the numbers fast is that they can be multiplied and that every positive one has a root. Then there is an order, and between the fractions there is no room.

Where the numbers can be renamed, the group is a bad witness. It sees every line and every right angle, and on the right paper it takes a star for a pentagon.
:::
