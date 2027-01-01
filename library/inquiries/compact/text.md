title: One for all
question: When is one number enough for all?
design: compact
needs: sequences and their limits, continuous functions; derivatives and an integral in two tasks
colour: #80406a
form: chapters

# A box of balls
@ Must a game that always ends be over by a fixed time?

In a box there are finitely many balls. On each of them stands a number, $1$ or $2$ or $3$ and so on. You play alone, and in each step you take one ball out. A ball with the number $1$ is thrown away. For a ball with a larger number you may put new balls into the box, a finite number of them, but *as many as you like*. Each of them must bear a smaller number than the one that you took out. For one ball with a $3$ you may put in a thousand balls with a $2$ and a million with a $1$.

The game is over when the box is empty.

:::piece balls
:::

*Try to play for ever.* Begin with a $3$ and put in a thousand balls with a $2$. If you then put in three balls with a $1$ for each of them, the box becomes fuller a thousand times in a row. In place of a thousand you may take any number.

:::try family
Can you play for ever?
+++ A hint
Suppose that somebody does. Draw a family tree: the balls that are put in for a ball are its children.
+++ Another hint
In an endless game the family has infinitely many members. The balls that were in the box at the beginning are finitely many. So one of them has infinitely many descendants. And its children?
+++ Ours
No. Suppose that somebody plays for ever. In each step a ball is taken out, so infinitely many balls take part. Each of them is in the box at the beginning or descends from a ball that was. These are only finitely many, so one of them has infinitely many descendants. Call it $b_0$. It has only finitely many children, so one of its children has infinitely many descendants. Call it $b_1$. In the same way $b_1$ has a child $b_2$ with infinitely many descendants, and so on without end.

But a child bears a smaller number than its parent. So the numbers on $b_0, b_1, b_2, \dots$ become smaller for ever, and this is impossible for whole numbers above $0$.
:::

The proof has two halves. The second is about numbers. The first is about families of every kind, and we shall need it again and again.

:::law The endless branch
If a family that begins with one member has infinitely many members, and each of them has only finitely many children, then there is an endless line in it: a first member, a child of it, a child of this child, and so on for ever.
:::

It is called [Kőnig's lemma](A:comb.ramsey.konig), after Dénes Kőnig. The proof stands in the answer above: always go on with a child that has infinitely many descendants. One can never get stuck.

So each game comes to an end. Does this mean that you can say, before you begin, after how many steps it will be over at the latest?

:::try bound
In the box there is a single ball with the number $2$. How long can the game last? Now let the rule be stricter: *at most ten* balls may be put in for one. How long can a game last that begins with a single $2$? With a single $3$?
+++ A hint
A ball with the number $1$ always costs one step. What does a $2$ cost?
+++ Ours
Put in $n$ balls with a $1$ for the $2$. Then the game lasts $1 + n$ steps, and $n$ was at your choice. *There is no bound.* Each game ends, but no number of steps is enough for all games.

With at most ten balls, let $L_m$ be the greatest number of steps that a ball with the number $m$ and all its descendants can cost. Then $L_1 = 1$, $L_2 = 1 + 10 \cdot 1 = 11$ and $L_3 = 1 + 10 \cdot 11 = 111$. So now one number is enough for all games: from a single $3$, no game lasts longer than $111$ steps.
:::

*Each game ends* is one statement, and *there is a number of steps after which all games are over* is another one. In the first, each game has a number of its own. In the second, one number serves them all. The second is much stronger. And yet it sometimes comes for nothing.

:::answer 0
A first answer, however rough. **When is one number enough for all?** What was different under the stricter rule?
:::

:::law From each to all
In some game let there be only finitely many possible moves in each position. If each play that begins in a certain position ends, then there is a number $N$ such that all of them are over after at most $N$ moves.
:::

*Proof.* Call a position *long* if for each number there is a play from it that lasts longer. Suppose that the beginning is long. Then it has at least one next position, for otherwise the play would be over at once, and it has only finitely many. If from each of them there were a bound for all plays, we could take the greatest of these bounds and add $1$, and the beginning would not be long. So one of the next positions is long. Go there. It has a long next position as well, and so on. In this way one plays for ever. But each play ends. $\square$

What was needed? *Among finitely many numbers (at least one) there is a greatest one.* With infinitely many possible moves there would be infinitely many bounds, and these need not have a greatest one. Here lies the whole difference between the two rules for the balls.

# Every endless row
@ Can one search through infinitely many cases and be finished?

A *stream* is an endless row of zeros and ones, such as
$$0\,1\,0\,1\,0\,1\,0\,1\dots \qquad\text{or}\qquad 1\,1\,0\,0\,1\,0\,0\,1\dots$$
There are infinitely many streams, and each is infinitely long. Somebody asks a question that has the answer yes or no for each stream. *Is there a stream with the answer yes?* It seems that one would have to look for ever.

The questions are to be honest in one respect. Whoever answers one looks at the places of the stream, one after the other. Which place they look at next may depend on what they have seen. But for each stream they must be able to give the answer after finitely many looks.

:::piece search
:::

*Choose a question, and let it be asked again and again.* A place that nobody has looked at is left open. When the question looks at an open place, it is told $0$. If it looks at this place again, it is told the same as before, and this does not count as a new look. So each place is noted once, in the order of the first visits. If the answer is no, the last $0$ in these notes is changed to $1$, all notes after it are struck out, and the question is asked again. When there is no $0$ left in the notes, the search is over.

Why is nothing left out? Think of each open place as a fork in a road, with $0$ on the left and $1$ on the right. First the search goes to the left everywhere. After a no it goes back to the last fork at which it went to the left, and goes to the right there. At all forks behind this one it had already gone to the right, so everything on the left side of this fork has been searched. After the turn it goes to the left again at each new fork. So the ways are tried in turn, from left to right, until the first yes. If there is a yes, the way that led to it shows streams with this answer. If there is none, all ways have been tried, and each stream follows one of them. Whenever the search stops, it has told the truth about *all* streams, also about those that it has never seen.

:::try stops
Why does the search always stop? Show even more: for each honest question there is a number $N$ such that $N$ looks are enough for every stream.
+++ A hint
Think of it as a game. One player asks for places, and the other one says $0$ or $1$.
+++ Another hint
How many possible moves are there? What would an endless play be?
+++ Ours
A position of the game is what has been seen so far. The question says which place comes next (nobody needs to look at the same place twice), and there are two moves: the place holds $0$, or it holds $1$. The play ends when the question gives its answer.

Suppose that some play goes on for ever. Then infinitely many places have been given a $0$ or a $1$. Put these at their places in a stream, and put $0$ at all others. For this stream the question looks at one place after the other and never answers. But it is honest. So each play ends.

There are only two moves in each position. From each to all: there is a number $N$ such that all plays are over after at most $N$ looks. So there are at most $2^N$ plays. The search goes through them one by one, until the first yes or until none is left, and it never meets the same play twice. So it stops.
:::

:::law Finitely many looks
Let a question about streams be answered for each stream after finitely many looks. Then there is one number $N$ such that for each stream at most $N$ looks are needed.
:::

One need not know $N$ in order to search. The search stops by itself. Ulrich Berger [wrote the first program of this kind in 1990](https://math.andrej.com/2007/09/28/seemingly-impossible-functional-programs/), and Martín Escardó has called such programs *seemingly impossible*.

:::try same
Two people have each written an honest question about streams, in quite different ways. How can one find out in a finite time whether the two questions give the same answer for *every* stream?
+++ Ours
Make a new question out of them: "do the two answers differ?" It is honest, for one can ask the first question and then the second, and both need finitely many looks. Search for a stream with the answer yes. The search stops. If it finds a stream, the questions are different, and one even sees where. If it finds none, they agree for all streams.
:::

This is remarkable. For questions about *whole numbers* nothing of this kind is possible: no procedure can decide for every two programs whether they give the same answer for all whole numbers. For such a procedure could also find out whether a program ever stops. It would compare the question "has it stopped after $n$ steps?" with the question whose answer is always no. But nobody can find this out for every program. Otherwise one could write a program that reads the text of a program and stops exactly if that program, given its own text, does *not* stop. Give the new program its own text. Then it stops exactly if it does not stop.

Yet the whole numbers are fewer than the streams. For each of the numbers $1, 2, 3, \dots$ there is a stream of its own, the one whose only $1$ stands at this place. But no list contains all streams: it misses the stream that differs from the first one in the list at the place $1$, from the second one at the place $2$, and so on. Moreover, each whole number is finite. It is not the number of cases that counts.

:::try dishonest
"Is there a $1$ somewhere in the stream?" Why does the law say nothing here? Now take endless rows of *whole numbers* instead of zeros and ones. The question is: "look at the first number $n$, and then at the next $n$ places; are they all $0$?" Is this question honest? Is there an $N$?
+++ Ours
The first question is not honest. For the stream $0\,0\,0\dots$ one can look as long as one likes and never knows that no $1$ will come. A single stream spoils it.

The second question is honest: after $1 + n$ looks it has its answer. But $n$ can be any number, so there is no $N$. The law does not hold for rows of whole numbers. In a position of the game there are now infinitely many moves. It is the box of balls without the stricter rule.
:::

So there are two ways to lose the one number for all. *There may be a single case that has no number at all.* Or each case has one, and there are too many possibilities in one step.

:::try first
Give each stream a number: the place of its first $1$, and to the stream $0\,0\,0\dots$, which has none, the number $0$. Now each stream has a number, and in each step there are only two possibilities. Is one number enough for all? What is different from the number of looks?
+++ A hint
Look at the streams that begin with a thousand zeros.
+++ Ours
No. The first $1$ can come as late as one likes.

The number $0$ of the stream $0\,0\,0\dots$ is worth nothing to its neighbours. A stream may agree with it at the first thousand places and have a number above a thousand. The number of looks is not like this. If a question answers after $n$ looks at places up to $p$, then it needs just the same $n$ looks for *every* stream that agrees with this one up to the place $p$.
:::

This is the third way, and it is easily overlooked. With the looks, the number of a case is also enough for all cases that are near enough to it, and this is what makes the proof work. *Where this is not so, there need not be one number for all.*

# Umbrellas
@ When do finitely many of infinitely many people suffice?

A street is one kilometre long. At *each* of its points stands somebody with an open umbrella. The umbrellas may be of any size, some a metre wide, others less than a hair. It begins to rain. Everybody is dry, for each of them stands under their own umbrella. Now all but finitely many go home. Can those who stay be chosen so that the whole street is still dry?

:::piece umbrellas
:::

*Choose the sizes.* The street is cut in halves, the halves again, and so on, as long as there is a piece in which nobody stands whose umbrella covers the whole piece. In the last choice the person at one third has no umbrella.

:::try halves
In the three choices where everybody has an umbrella, why does the cutting always stop? And in "Nobody at one third", which piece still needs cutting after every round?
+++ A hint
What would happen if it did not stop? You know the endless branch. For the second question, look at who could keep the point $\frac13$ dry.
+++ Ours
First let everybody have an umbrella. Each piece that is not yet covered by one of its people is cut into two. So the pieces are a family with at most two children each. If the cutting never stopped, there would be an endless line of pieces, each one half of the piece before, and none covered by somebody in it.

The left ends of these pieces never go back and stay on the street. So they have a limit $c$, and $c$ lies in each of the pieces. At $c$ stands somebody too, and their umbrella reaches a distance $r > 0$ to both sides. But one of the pieces is shorter than $r$, and it contains $c$. So it lies under this umbrella, and there was no reason to cut it. This is a contradiction.

In "Nobody at one third" it is the piece with the point $\frac13$. Halving never cuts at $\frac13$, so after each round this point lies in exactly one piece. Whoever else stands in this piece has an umbrella that reaches less far than to $\frac13$, and the person at $\frac13$ has none. So nobody covers this piece, however often it is cut. The proof above breaks down at $c = \frac13$, where there is no $r > 0$.
:::

:::law Umbrellas
Let each $x$ from $0$ to $1$ have a number $r(x) > 0$. Then the stretch from $0$ to $1$ can be cut into finitely many pieces such that in each piece there is an $x$ whose distance from all points of the piece is less than $r(x)$.
:::

It does not matter by what rule the numbers $r(x)$ are given, nor whether there is a rule. The numbers $r(x)$ may come as near to $0$ as they like.

Nobody can be spared beforehand. Let the umbrella of the person at $\frac25$ reach one centimetre, and let everybody else have an umbrella that reaches only half as far as $\frac25$ is away. Then nobody else keeps the point $\frac25$ dry, so this person has to stay. And if this person had no umbrella, near $\frac25$ infinitely many people would be needed. *Each* point must have its umbrella.

What is this good for? In analysis one often knows something near each point, with a number of its own for each point. The umbrellas turn it into a statement about the whole stretch, in finitely many steps.

:::try flat
A function $f$ on the numbers from $0$ to $1$ has at each point the derivative $0$. Show with the umbrellas that $f(1) = f(0)$.
+++ A hint
Let $\varepsilon > 0$. What does $f'(x) = 0$ say about $f(y) - f(x)$ for $y$ near $x$?
+++ Another hint
Let $u \le x \le v$ be close to each other. Compare $f(v) - f(u)$ with $\varepsilon(v - u)$, and add up.
+++ Ours
Let $\varepsilon > 0$. Since $f'(x) = 0$, there is $r(x) > 0$ such that $|f(y) - f(x)| \le \varepsilon|y - x|$ for all $y$ with $|y - x| < r(x)$. Cut the stretch into finitely many pieces as in the law. Let a piece go from $u$ to $v$, and let $x$ be its person. Then
$$|f(v) - f(u)| \le |f(v) - f(x)| + |f(x) - f(u)| \le \varepsilon(v - x) + \varepsilon(x - u) = \varepsilon(v - u) .$$
Add this up over all pieces. The lengths add up to $1$, so $|f(1) - f(0)| \le \varepsilon$. This is true for each $\varepsilon > 0$, so $f(1) = f(0)$.
:::

:::try tolerance
A function $f$ is continuous on the numbers from $0$ to $1$. So for each $\varepsilon > 0$ each $x$ has a distance of its own within which the values differ from $f(x)$ by less than $\varepsilon$. Show that there is *one* distance $\delta > 0$ for the whole stretch: if $x$ and $y$ are nearer to each other than $\delta$, then $|f(x) - f(y)| < \varepsilon$. Is it still true for the function $\frac1x$ on the numbers with $0 < x \le 1$?
+++ A hint
If $y$ is near $x$, and $x$ is under the umbrella of somebody who stays, then $y$ need not be under it. So make the umbrellas smaller than they could be.
+++ Another hint
Let $f$ differ from $f(x)$ by less than $\frac\varepsilon2$ up to the distance $R(x)$, and give $x$ an umbrella of half this size.
+++ Ours
For each $x$ there is $R(x) > 0$ such that $|f(z) - f(x)| < \frac\varepsilon2$ for all $z$ nearer to $x$ than $R(x)$. Let $r(x) = \frac12 R(x)$. Finitely many umbrellas of these sizes cover the stretch. Let $\delta$ be the smallest of their finitely many numbers $r(x_i)$.

Now let $x$ and $y$ be nearer to each other than $\delta$. The point $x$ is under some umbrella, say that of $x_i$. So its distance from $x_i$ is less than $r(x_i)$, and that of $y$ is less than $r(x_i) + \delta \le 2r(x_i) = R(x_i)$. So $f(x)$ and $f(y)$ both differ from $f(x_i)$ by less than $\frac\varepsilon2$, and from each other by less than $\varepsilon$.

*For $\frac1x$ it is false.* At the points $\frac1n$ and $\frac1{n+1}$ the values differ by $1$, and the points are as near to each other as one likes. The missing point $0$ has no umbrella.
:::

This is called uniform continuity. [Every continuous map from a compact space with a distance to a space with a distance has it](A:top.compact.heine-cantor). What *compact* means we now explain.

## The word for it

The street has two properties that we have used. It could be cut into finitely many small parts, again and again, and what closes in on itself closes in on *a point of the street*. Other sets have these properties too. For a closed and bounded set in the plane one cuts a square into four smaller ones, in space a cube into eight, throws away the parts without a point of the set, and the proof is the same. With $d$ coordinates in place of two or three one cuts into $2^d$ parts. On an endless line of parts, each half as wide as the one before, each coordinate has a limit. The point with these coordinates belongs to the set, since the set is closed.

:::found
A set $X$ is *compact* if the following is true. Whatever number $r(x) > 0$ is given to each point $x$ of $X$, one can choose finitely many points of $X$ such that each point of $X$ has a distance less than $r(x)$ from one of the chosen points $x$.
:::

So each closed and bounded set is compact, in the plane, in space, and with any finite number of coordinates. The streams are compact as well, if one calls two streams near when they agree on a long beginning. (Let their distance be $2^{-j}$ if the place $j$ is the first at which they differ.) Suppose that finitely many umbrellas are never enough for all streams. Then they are never enough for those that begin with $0$, or never for those that begin with $1$. Among these it is again so for one of the two possible next digits, and so on. This leads to a stream. But its umbrella covers all streams that agree with it on a certain beginning, a contradiction. In spaces without distances one speaks of coverings by open sets instead of umbrellas.

:::try end
The street without its right end consists of all $x$ with $0 \le x < 1$. Give each point an umbrella so that no finite number of people is enough. Do the same for the whole endless line.
+++ Ours
Do not take $r(x) = 1 - x$, for then the umbrella of the person at $0$ covers the whole street. Take $r(x) = \frac12(1 - x)$. Then the umbrella of $x$ ends at $\frac12(1 + x)$, before the missing end. Of finitely many umbrellas one reaches farthest, and beyond it the street is wet.

On the endless line give everybody an umbrella with $r(x) = 1$. Finitely many cover only a bounded part.
:::

:::read R:dev.top.finite.induction.one-margin-for-all | Is there one margin for all points?
What one can prove by going from small parts to the whole, and how large the best margin is.
:::

:::answer 1
**When is one number enough for all?** Compare the balls, the streams and the umbrellas. What is the finite choice in each of them, and what must not be missing?
:::

# The largest number is 1
@ What is a proof worth that begins with "take the best one"?

*Theorem. The largest positive whole number is $1$.* Proof. Let $n$ be the largest positive whole number. If $n$ were not $1$, then $n^2$ would be larger than $n$, and $n$ would not be the largest. So $n = 1$.

This [joke is due to Oskar Perron](https://susam.net/perrons-paradox.html). There is only one mistake in it, and it is in the word "let". Everything else is correct: a number other than $1$ is not the largest. Whoever laughs about it should look at the next proof.

## A fence

You have a fence of a given length and may enclose a piece of land with it. The fence is a closed line that does not cross itself, and the form is all that it encloses, together with the fence. Which form gives the largest area? Jakob Steiner had an answer that everybody can follow. Suppose that we have the best form.

:::try convex
Show that the best form has no dent. More precisely, with any two of its points it contains the straight segment between them.
+++ Ours
If it has a dent, stretch a rope around the whole form. The rope encloses all of the form and also the dent, so it encloses more area. Enlarge the new form until the rope has the full length again, if it was shorter. Then its area is larger still. So a form with a dent is not the best.

*What is the rope?* Choose finitely many points of the fence that do not all lie on one line. The smallest form without dents that contains them is a polygon, and its corners are some of these points. Let $H$ be the union of all polygons that one gets in this way. It has no dents, for two of these polygons always lie in a third one, that of all their points together. Each of the polygons can be cut into triangles with corners on the fence. So $H$ consists of the points $\alpha a + \beta b + \gamma c$, where $a, b, c$ are points of the fence and $\alpha, \beta, \gamma \ge 0$ have the sum $1$. From a sequence of such points one can choose a part for which $a, b, c, \alpha, \beta, \gamma$ all have limits. So $H$ is closed. The rope is the border of $H$.

*The rope is a closed line that does not cross itself.* The form $H$ contains a triangle, so it contains a disc about some point $o$. On each ray from $o$ there is a last point $l$ of $H$, since $H$ is closed and bounded. Every point of the ray before $l$ lies in the inside of $H$: reduce the disc towards $l$, and all these smaller discs belong to $H$, as $H$ has no dents. So each ray meets the border in exactly one point, the last one. Now let the directions of some rays tend to a direction. A part of their last points has a limit. It lies on the ray with this direction and on the border, so it is the last point there. This holds for each such part, so the last points themselves tend to it. So when the ray turns once around, its last point runs without jumps once through the whole border. *The same is true for every form without dents that contains a disc.*

*The rope is not longer than the fence.* First take one of the polygons. The fence visits all these corners, in some order, and the shortest closed way through the corners of a polygon without dents is the border of the polygon: a way that crosses itself can be made shorter by joining the four ends at the crossing differently. So this polygon is not longer than the fence. Now take the rope around the whole form. Its length is the least number that is not exceeded by any polygon with its corners on the rope, one after the other. Each such polygon lies in one of the polygons from which $H$ was made. For each of its corners lies in one of them, and these finitely many lie together in one. And a polygon without dents that lies in another one is not longer, since one gets it from the other one by finitely many straight cuts.
:::

Choose two points $A$ and $B$ of the fence that cut its length into halves. The segment $AB$ cuts the area into two parts. For if $AB$ lay on the border, one of the two ways along the fence from $A$ to $B$ would be this segment, and the other way would be longer, since the form has an area. But both ways have the same length. So the segment runs through the inside, and the two ways lie on different sides of it.

:::try mirror
Show that the two parts have the same area, and that each of them, together with its mirror image in the line $AB$, is again a best form.
+++ Ours
If one part were larger, we could throw away the other one and put the mirror image of the larger part in its place. The fence would have the same length and the area would be larger. So the parts are equal. Then the form made of one part and its mirror image has the same length and the same area as the best form. So it is a best form too.
:::

Now look at one half. On its fence choose any point $P$ between $A$ and $B$, but not $A$ or $B$ itself. The segments $AP$ and $BP$ cut the half into a triangle and two sickles.

:::piece hinge
:::

*Think of the sickles as cut out of wood and joined by a hinge at $P$.* Open and close the hinge. The length of the fence does not change, nor do the areas of the sickles.

:::try angle
At which angle is the area largest? What follows for the best form?
+++ A hint
Only the area of the triangle changes. Two of its sides are fixed.
+++ Another hint
What do all points $P$ have in common that see a segment $AB$ at a right angle?
+++ Ours
The triangle has the area $\frac12\,|AP|\,|BP|\sin\varphi$, where $\varphi$ is the angle at $P$. It grows as long as $\varphi$ comes nearer to a right angle, and it is largest there.

Suppose that in our half $\varphi$ is not a right angle. The half and its mirror image form a best form without dents. So at $A$ and at $B$ the half has angles of at most a right angle. Open or close the hinge a little towards the right angle. If this is little enough, the angles at $A$ and at $B$ remain smaller than two right angles, so the half still lies on one side of the line $AB$. *And the sickles do not run into each other.* For the form has no dents, so there is a line through $P$ with the whole form on one side. (Take points $p$ outside the form that tend to $P$. Through each of them there is such a line, at a right angle to the way from $p$ to the nearest point of the form. Put an arrow of length $1$ on each of these lines, at a right angle to it and towards the form. A part of these arrows has a limit, and the line through $P$ at a right angle to this limit has the whole form on one side too.) Each sickle lies in the angle between its side of the triangle and this line. These two angles and $\varphi$ make up two right angles together. After a small movement they make up less than four right angles, so the two sickles still have only the point $P$ in common.

So the half with its mirror image is a form with the same length of the fence and a larger area. This is a contradiction.

So from *each* point $P$ of the fence other than $A$ and $B$ one sees $AB$ at a right angle. The points with this property form the circle over $AB$ as its diameter, without $A$ and $B$. So the fence of the best form is a circle.
:::

It is a wonderful proof. What does it prove? *A form whose fence is not a circle is not the best.* Perron's proof has shown just as much: a number that is not $1$ is not the largest. Dirichlet, Steiner's colleague in Berlin, [tried without success to convince him](https://www.math.chalmers.se/Math/Grundutb/GU/MMG720/S17/isoperi_en.pdf) that something was missing.

## When is the best one there?

:::law The best one is there
Let $X$ be compact and not empty, and let $f$ be a continuous real function on $X$. Then there is a point of $X$ at which $f$ has its greatest value.
:::

:::try best
Prove it with umbrellas. Suppose that no value is the greatest.
+++ A hint
Then each $x$ knows somebody better: a point $x'$ with $f(x') > f(x)$. For which other points is $x'$ better too?
+++ Another hint
Let finitely many stay. Which of the finitely many $x'$ is the best one, and under whose umbrella does this point stand?
+++ Ours
Suppose that there is no greatest value. Then for each $x$ there is a point $x'$ with $f(x') > f(x)$. As $f$ is continuous, $f(x')$ is larger than $f(y)$ for all $y$ near $x$. Let $r(x)$ say how near. So $x'$ is better than everybody under the umbrella of $x$.

Finitely many umbrellas are enough. They belong to $x_1, \dots, x_n$. Among the finitely many points $x_1', \dots, x_n'$ let $z$ be one with the greatest value. The point $z$ is under one of the umbrellas too, say that of $x_i$. So $f(z) < f(x_i') \le f(z)$. This is a contradiction.

In a compact space without a distance take the set of all $y$ with $f(y) < f(x')$ in place of the umbrella of $x$. It is open and contains $x$, so finitely many of these sets cover $X$, and the proof goes on as before.
:::

For the whole numbers the proof breaks down where it must. Each number $n$ knows a better one, $n + 1$. But no finite number of umbrellas covers all numbers.

:::read R:dev.ana.cont.extreme.fastest-kilometre | What does a closed interval give?
Greatest values on a stretch, and what they are good for.
:::

:::try product
Among all rows of ten numbers $x_1, \dots, x_{10} \ge 0$ with the sum $1$, which one has the largest product? This time give a complete proof, in the manner of Steiner. What follows for any ten positive numbers and their average?
+++ A hint
If two of the numbers are different, make the product larger.
+++ Another hint
Why is there a best row? The rows are points in a space with ten coordinates.
+++ Ours
*The best row is there.* The rows with $x_i \ge 0$ and the sum $1$ form a closed and bounded set in the space with ten coordinates. So this set is compact. The product is a continuous function. So it has a greatest value on this set.

*It is the row of equal numbers.* The greatest product is positive, since the row of equal numbers has a positive product. So in the best row no number is $0$. If two of the numbers were different, $x \neq y$, we could replace both by $\frac{x + y}2$. The sum remains, and
$$\left(\frac{x + y}2\right)^2 - xy = \left(\frac{x - y}2\right)^2 > 0 .$$
So the product would become larger. So all numbers are equal, and the greatest product is $\left(\frac1{10}\right)^{10}$.

For any ten positive numbers with the sum $s$, divide by $s$. One finds that their product is at most $\left(\frac s{10}\right)^{10}$. *The tenth root of the product is at most the average*, and they are equal only if all numbers are.
:::

With the first half, the second one is a proof. Without it, it would be a proof in the manner of Perron. Steiner's proof needs a first half too. But the forms are not points of a space with ten coordinates, nor with a thousand. What does it mean that the space of *all forms* is compact?

# A table for every form
@ Can one choose from infinitely many forms some that settle down?

Take a sheet of squared paper and lay a form on it. For each square write down whether the form meets it, that is, whether they have a point in common. (The squares are to include their borders.) Then take paper with squares half as large, and again half as large, and so on. The tables describe the form better and better.

:::piece cells
:::

*Two forms, and the squares that they meet.* Pull the second one and change its size until both have the same table. How far apart can they still be?

We say that two forms $K$ and $L$ are *nearer than $\varepsilon$* if each point of $K$ has a distance less than $\varepsilon$ from some point of $L$, and each point of $L$ from some point of $K$. A form is here any closed set in a fixed large square, not empty, thin or thick, with or without holes.

:::try table
Let the squares have the side $h$. Show that two forms with the same table are nearer to each other than $2h$. Infinitely many forms $K_1, K_2, K_3, \dots$ are given in the large square. Show that infinitely many of them are nearer to each other than one millimetre.
+++ Ours
Let $p$ be a point of $K$. It lies in some square, and $K$ meets this square. So $L$ meets it as well, in a point $q$. Two points of a square with the side $h$ have at most the distance $\sqrt2\,h$, and this is less than $2h$.

Take $h$ to be half a millimetre. The large square has only finitely many small ones, so there are only finitely many tables. So infinitely many of the forms have the same one.
:::

This is the step that leaves a finite choice. Now it has to be done for all sizes of squares at the same time.

:::law A selection of forms
From each sequence of forms in the large square one can choose a part that settles down: there is a form $K$, and the chosen forms come nearer to $K$ than each $\varepsilon > 0$, from some place on.
:::

*Proof.* Let the paper number $k$ have squares of the side $h_k$, each a quarter of a square of the paper number $k - 1$. Infinitely many of the given forms have the same table on the first paper. Call this table $T_1$. Among these infinitely many forms, infinitely many have the same table $T_2$ on the second paper, and so on. Choose a form with the table $T_1$, then a later one with the tables $T_1$ and $T_2$, then a later one with $T_1$, $T_2$ and $T_3$, and so on. So the chosen form number $j$ has the tables $T_1, \dots, T_j$.

Now the limit has to be made. Let $U_k$ be the union of the squares that are marked in $T_k$, and let $K$ consist of the points that lie in all $U_k$. This set is closed.

Let the number $j$ of a chosen form be at least $k$. *Each point of $K$ is near this form.* For it lies in a marked square of $T_k$, and the form meets this square. *Each point of the form is near $K$.* For it lies in a marked square $Q_k$ of $T_k$. The chosen form number $k + 1$ meets $Q_k$, and it does so in one of its four quarters. So one of the quarters is marked in $T_{k+1}$. Call it $Q_{k+1}$. In the same way $Q_{k+1}$ contains a marked square $Q_{k+2}$, and so on. The squares close in on a point, and it lies in all $U_k, U_{k+1}, \dots$ As $U_k$ is contained in $U_{k-1}$, it also lies in those before. So it is a point of $K$, and it is in $Q_k$. So $K$ and the form are nearer to each other than $2h_k$, and $K$ is not empty. $\square$

*A form is a stream.* The tables answer one yes-or-no question after the other, and the selection goes along an endless branch.

*So the forms are compact in the old sense too.* Give each form $K$ an umbrella $r(K) > 0$, and suppose that finitely many of them never cover all forms. On the first paper there are finitely many tables. So for one of them, $T_1$, finitely many umbrellas do not cover the forms with this table. Among these forms there is in the same way a table $T_2$ on the second paper, and so on. For each $k$ choose a form with the tables $T_1, \dots, T_k$. As we have just seen, these forms lead to a form $K$, and *every* form with the tables $T_1, \dots, T_k$ is nearer to $K$ than $2h_k$. For large $k$ this is less than $r(K)$. So the umbrella of $K$ alone covers all of them, and this is a contradiction.

## The best form is there

Let forms $K_1, K_2, \dots$ without dents settle down to a form $K$. (*Without dents* means again: with two points they contain the segment between them.) Then $K$ has no dents either. For let $p$ and $q$ be points of $K$, and $m$ a point of the segment between them. The form $K_j$ has points $p_j$ and $q_j$ that tend to $p$ and $q$, and the point that divides the segment from $p_j$ to $q_j$ in the same ratio lies in $K_j$ and tends to $m$. So there are points of $K$ as near to $m$ as one likes, and as $K$ is closed, $m$ belongs to $K$.

What about the area, and the length of the border?

:::try squeeze
Let $K$ and $L$ be forms without dents that are nearer to each other than $\varepsilon$, and let $K$ contain a disc with the radius $r > \varepsilon$ about the point $0$. For $0 < \lambda < 1$ let $\lambda K$ be the form $K$, reduced towards $0$ by the factor $\lambda$. Show that $L$ contains $\left(1 - \frac\varepsilon r\right)K$.
+++ A hint
If a point $p$ does not lie in $L$, go from $p$ to the nearest point of $L$. The line through $p$ at a right angle to this way has all of $L$ strictly on one side.
+++ Another hint
Walk from $p$ to the other side of this line, at a right angle to it, by a distance $\varepsilon$. Is the point that you reach in $K$?
+++ Ours
Suppose that $p = \left(1 - \frac\varepsilon r\right)k$ with $k$ in $K$ does not lie in $L$. As $L$ is closed, it has a point $a$ that is nearest to $p$. Take the line through $p$ at a right angle to the segment from $p$ to $a$. All of $L$ lies strictly on the side of $a$. For if a point $b$ of $L$ were on the line or behind it, the angle at $a$ between the directions to $p$ and to $b$ would be smaller than a right angle. The segment from $a$ to $b$ belongs to $L$, as $L$ has no dents, and near $a$ it would have points that are nearer to $p$ than $a$ is.

Let $q$ be the point that one reaches from $p$ by going a distance $\varepsilon$ to the other side, at a right angle to the line. Then $q = \left(1 - \frac\varepsilon r\right)k + \frac\varepsilon r\,d$, where $d$ has the distance $r$ from $0$. So $d$ lies in $K$, and $q$ divides the segment from $k$ to $d$. As $K$ has no dents, $q$ lies in $K$. But all points of $L$ are farther from $q$ than $\varepsilon$. This is a contradiction.
:::

:::piece squeeze
:::

*Move $k$ along the border, turn the blue line and change $\varepsilon$.* The point $p$ is $\left(1 - \frac\varepsilon r\right)k$, so it lies on the dashed form, which is $K$, reduced by this factor. From $p$ one goes the distance $\varepsilon$ at a right angle to the blue line and reaches $q$. The point $d$ lies in the same direction from $0$, at the distance $r$. Whatever direction the line has, $d$ lies in the disc, and $q$ lies between $k$ and $d$. So $q$ never leaves the form $K$. If $p$ were not in $L$, then for some direction of the line all of $L$ would lie on the other side of it. Then $q$ would be a point of $K$ that is farther than $\varepsilon$ from all of $L$.

:::try settle
Let forms $K_j$ without dents settle down to a form $K$ that contains a disc. Show that their areas tend to the area of $K$, and the lengths of their borders to the length of its border.
+++ A hint
Use the last result twice, once for $K$ and $L = K_j$, and once with the two exchanged.
+++ Ours
Let the disc have its centre in $0$. For late $j$ the form $K_j$ contains $\lambda K$ with $\lambda$ as near to $1$ as one likes. So $K_j$ too contains a disc about $0$, whose radius is not much smaller. Now exchange the two: for late $j$ also $K$ contains $\lambda K_j$.

All these forms contain discs. If one form of this kind without dents lies in another, its area is not larger, and *its border is not longer*. For the length of such a border is the least number that is not exceeded by any polygon with its corners on the border, one after the other. Such a polygon in the inner form is made from the outer form by finitely many straight cuts, and each cut replaces a piece of the border by a straight way. So the area of $K_j$ is between $\lambda^2$ and $\lambda^{-2}$ times that of $K$, and the length of its border between $\lambda$ and $\lambda^{-1}$ times that of $K$.
:::

Now we can write the missing half. Two points of a fence of the length $1$ are at most $\frac12$ apart, for one of the two ways between them along the fence is not longer than that. The points of a form that are farthest to the left, to the right, above and below lie on its fence. So each form with such a fence can be shifted into one and the same square of the side $1$, and its area is at most $1$. So there is a least number $a$ that no enclosed area exceeds. Choose forms $K_1, K_2, \dots$ whose areas tend to $a$. We may assume that they have no dents, for as we have seen a rope around a form makes it only better. Shift them into the square. By the selection a part of them settles down to a form $K$ without dents.

Could $K$ be a mere segment or a point? Then the forms would be enclosed in thinner and thinner strips, and their areas would tend to $0$. But $a$ is not $0$. So $K$ contains a disc. Then its border is a closed line that does not cross itself, its area is $a$, and its border has the length $1$. *It is a best form.* By Steiner's proof its fence is a circle.

:::law The fence
The largest area that one can enclose with a fence of the length $1$ is $\frac1{4\pi}$. A form has this area exactly if its fence is a circle.
:::

:::read R:dev.ana.fourier.isoperimetric.always-improve | The same theorem, seen by a different eye
There it is proved for smooth fences, by splitting the walk along the fence into waves.
:::

The best form is there, and this time we also know it. It need not be so.

:::try cover
A *cover* is a form without dents that can hide every flat thing in which no two points are farther apart than $1$. (The thing may be turned, shifted and laid on its other side.) The square with the side $1$ is a cover, for a thing of this kind is at most $1$ wide in each direction. Show that among all covers there is one with the smallest area.
+++ A hint
A cover must hide the disc with the diameter $1$. How long can a cover be if its area is at most $1$?
+++ Another hint
Take covers whose areas tend to the least possible value, and select. Why is the limit a cover? For each thing there is a place in each of the covers.
+++ Ours
Let $a$ be the greatest number such that every cover has at least the area $a$. Take covers $K_1, K_2, \dots$ with areas that tend to $a$, all of them at most $1$. Each contains a disc with the diameter $1$. Shift them so that it has its centre in $0$. If $K_j$ has a point at the distance $\ell$ from $0$, it contains the triangle with this point and the diameter of the disc at a right angle to the direction of the point. Its area is $\frac\ell2$, so $\ell \le 2$. So all covers lie in one square, and we can select: a part of them settles down to a form $K$ without dents. It contains the disc, for it is closed. So its area is the limit $a$.

*$K$ is a cover.* Let $M$ be a thing of the given kind. We may assume that it is closed and not empty. For each of the selected forms there is a movement $g_j$ that brings $M$ into $K_j$. Choose a point $m_0$ of $M$. A movement is given by the choice of a side, by an angle from $0$ to a full turn about $m_0$, and by the shift that then brings $m_0$ to $g_j(m_0)$. These shifts are bounded, as $g_j(m_0)$ lies in $K_j$ and all forms lie in one square. So infinitely many of the movements have the same side, and a part of these has angles and shifts that tend to those of a movement $g$. For each point $m$ of $M$ the points $g_j(m)$ of $K_j$ tend to $g(m)$. So $g(m)$ lies in $K$. So $g$ brings $M$ into $K$.
:::

So a smallest cover exists. *Nobody knows what it looks like.* Henri Lebesgue asked for it in 1914.

:::answer 2
**When is one number enough for all?** And what has the *best* to do with it? What did one have to know about the space of all forms?
:::

# What comes back
@ Does anything have to repeat itself?

An endless text is written with finitely many letters. It may be a book, a stream, or a row of red and blue lamps along a road that has a beginning and no end. By a *part* we mean some letters that follow one another.

:::piece returns
:::

*Choose a text and a part of it.* The marks show where the part returns. What is the longest wait?

The first two texts are made by a rule. In the first, begin with $0$, put $0\,1$ for each $0$ and $1\,0$ for each $1$, and do this again and again:
$$0 \qquad 0\,1 \qquad 0\,1\,1\,0 \qquad 0\,1\,1\,0\,1\,0\,0\,1 \qquad \dots$$
Each row begins with the row before, so together they give an endless text. The second text begins with $0$ too, and $0\,1$ is put for each $0$ and $0$ for each $1$.

:::found
An endless text is *calm* if for each of its parts there is a number $d$ such that every stretch of $d$ letters contains this part.
:::

In a calm text no part comes only once. Whoever has read some word in it can be sure to read it again and again, and never has to wait for longer than a fixed time.

:::try rule
Show that the first text is calm.
+++ A hint
How long can one wait for a $0$?
+++ Another hint
Apply the rule $n$ times to the whole text. What becomes of the text, and what of each $0$ in it?
+++ Ours
The text consists of pairs $0\,1$ and $1\,0$. Among any three letters that follow one another there is a whole pair, so there is a $0$.

If one applies the rule to the whole text, one gets the same text again. Apply it $n$ times. Then each letter has become a block of $2^n$ letters, and each $0$ has become the same block $A_n$, the row that comes from $0$ after $n$ steps. So the text consists of blocks, and among any three blocks that follow one another there is an $A_n$. A stretch of $4 \cdot 2^n$ letters contains three whole blocks, so it contains $A_n$.

Now let any part be given. The text begins with $A_n$ for each $n$, so for large $n$ the block $A_n$ contains the part. So $d = 4 \cdot 2^n$ is enough.
:::

For the second text nearly the same proof works. No two ones follow one another in it, so among any two blocks that follow one another there is an $A_n$, and the block of a $1$ is not longer than that of a $0$.

:::try zeros
In the text $\ 0\,1\,0\,0\,1\,0\,0\,0\,1\,0\,0\,0\,0\,1\dots$ the stretches of zeros become longer and longer. It is the third text above. Is it calm? Which calm texts are there *all of whose parts* occur in it?
+++ Ours
It is not calm. For the part $1$ there is no $d$, since there are stretches of zeros of each length.

Let a calm text have all its parts from the given one. If it contained a $1$, then for some $d$ each stretch of $d$ letters would contain a $1$. So it would contain a part $1\,0^m\,1$, that is, two ones with $m$ zeros between them. As it is calm, this part would come back, so some longer part would contain $1\,0^m\,1$ twice. But in the row above $1\,0^m\,1$ stands at most once, for each $m$. So there is no $1$. Only $0\,0\,0\,0\dots$ remains, and it is calm.
:::

So even in a restless text there is a calm one hidden. Is this always so?

:::law The calm text
Let an endless text be written with finitely many letters. Then there is a calm endless text, each part of which is a part of the given one.
:::

*How to find it.* Call an endless text *possible* if all its parts are parts of the given one. The given text itself is possible. Let $w_1, w_2, w_3, \dots$ be all finite words, one after the other. When it is the turn of $w_n$, there are possible texts that avoid all words forbidden so far. If one of them avoids $w_n$ as well, *forbid* $w_n$. Otherwise let it be allowed. So at each time there are still possible texts without any of the words forbidden up to then.

:::try avoid
Show that there is a possible text $C$ that avoids *all* forbidden words at the same time.
+++ A hint
Its beginnings would form a family. Which words belong to it, and how many children does a word have?
+++ Ours
Call a finite word good if it is a part of the given text and contains no forbidden word. There are good words of each length $m$. For only finitely many words have a length of at most $m$. When all of them have had their turn, take a possible text without the words forbidden up to then. Its first $m$ letters are a good word.

A beginning of a good word is good. So the good words form a family. It begins with the empty word, and the children of a word are the good words that one gets by writing one more letter at its end. Each has finitely many children, and the family is infinite. So there is an endless branch, and it is the text $C$.
:::

:::try calm
Show that $C$ is calm.
+++ A hint
Suppose that a part $w$ of $C$ makes one wait for longer and longer. Use the endless branch once more, and find a text without $w$.
+++ Ours
Let $w$ be a part of $C$. So $w$ is not forbidden. Suppose that in $C$ there are arbitrarily long stretches without $w$. The parts of $C$ that do not contain $w$ then form a family in the same way, with members of each length, and its endless branch is a text $C'$. All parts of $C'$ are parts of $C$. So $C'$ is possible, avoids all forbidden words and does not contain $w$. But then $w$ would have been forbidden when its turn came, a contradiction. So some length $d$ is so large that each stretch of $d$ letters of $C$ contains $w$.
:::

The endless branch was used twice, once to find the text, and once to find one number $d$ for all places.

# What the bound does not say
@ What does one get, and what does one not get?

We have found many numbers that are enough for all: $N$ steps, $N$ looks, a distance $d$. In the laws nothing was said about how large they are.

:::try tower
Play with the balls under a new rule: *in step number $k$ you may put in at most $k$ balls.* So one may put in more and more. In the box is a single ball. Why is there, for each number on it, a bound for all games? Find a game that begins with a $3$ and lasts four steps, and one that begins with a $4$ and lasts fourteen. How long does the game of the hint last with a $5$?
+++ A hint
Always put in as many balls as allowed, each with a number that is smaller by just $1$. And when you have put in balls, finish one of them with all its descendants before you take out the next one. Let $f_m(k)$ be the number of the next step if a ball with the number $m$ is taken out in step $k$, and then all its descendants. Then $f_1(k) = k + 1$.
+++ Another hint
In step $k$ the ball $m$ is replaced by $k$ balls with the number $m - 1$. So $f_m(k)$ comes from $k + 1$ by applying $f_{m-1}$ in all $k$ times. Find formulas for $f_2$ and $f_3$.
+++ Ours
The number of the step belongs to the position. In step $k$ there are finitely many possible moves, and each game ends. So there is a bound, *from each to all*.

If one applies $f_1$ to $k + 1$ in all $k$ times, one gets $f_2(k) = 2k + 1$. Applying $x \mapsto 2x + 1$ doubles $x + 1$. So
$$f_3(k) = 2^k(k + 2) - 1 .$$
The game begins with step $1$. From a $3$ we get $f_3(1) = 5$, that is four steps. From a $4$ we get $f_4(1) = f_3(2) = 15$, that is fourteen steps. From a $5$ we get
$$f_5(1) = f_4(2) = f_3(f_3(3)) = f_3(39) = 2^{39} \cdot 41 - 1 = 22\,539\,988\,369\,407 .$$
So the game that begins with a $5$ lasts exactly $f_5(1) - 1 = 22\,539\,988\,369\,406$ steps, more than twenty-two million million. With a step in each second this takes more than seven hundred thousand years.
:::

And with a $6$? Then $f_6(1) = f_5(2) = f_4(f_4(3))$. We have $f_3(4) = 95$, and $f_3(95) = 97 \cdot 2^{95} - 1$ is larger than $10^{30}$. If one applies $f_3$ once more, one gets $f_4(3)$, so this number is larger than $2^{10^{30}}$. And $f_6(1)$ is larger than $2$ to the power $f_4(3)$. So it has far more than $10^{60}$ digits. The earth has about $10^{50}$ atoms, so one digit on each atom would not be enough. The game still ends, and there is still one number for all games. It is the *same law* that promises a bound in both cases. For the ten balls and a $3$ it is $111$. Here each bound is at least $f_6(1) - 1$, for the game of the hint has so many steps.

So what one gets from the law is that a number exists. Sometimes one can find it by trying everything, as with the streams: one goes through all plays, also after a yes. This comes to an end, and then one can count the looks. But the law does not say beforehand how long this will take. For the umbrellas and the calm texts the proof does not even say how to look. Whoever wants to know the number has to go back to the case in hand, as we did with the ten balls.

## What runs away

Sometimes there is not even a best one, and the law is silent. Karl Weierstrass published the following in 1870, against a way of proving things that was in common use at the time.

A road is to lead from the point $(-1, -1)$ to the point $(1, 1)$. It is the graph of a function $u$ with a continuous derivative, or is put together from finitely many such pieces without a gap. To build a slope costs money, but near the place $x = 0$ it is cheap. The cost is
$$\int_{-1}^1 x^2\,u'(x)^2\,dx .$$

:::piece ramp
:::

*Build as cheaply as you can.*

:::try cheapest
Which is the cheapest road? What changes if building costs the same at each place, so that the cost is $\int_{-1}^1 u'(x)^2\,dx$?
+++ A hint
Let the road climb only between $-\varepsilon$ and $\varepsilon$.
+++ Another hint
For the second question calculate $\int_{-1}^1 (u'(x) - 1)^2\,dx$.
+++ Ours
Let the road be level from $-1$ to $-\varepsilon$, climb evenly up to $\varepsilon$, and be level again. Its slope is $\frac1\varepsilon$ on the middle part, so it costs
$$\int_{-\varepsilon}^{\varepsilon} \frac{x^2}{\varepsilon^2}\,dx = \frac{2\varepsilon}3 .$$
This is as small as one likes. But no road costs $0$. For then $x\,u'(x)$ would be $0$ everywhere, so the road would be level on both sides of $0$, and as it does not jump, it would not climb at all. *So there is no cheapest road.*

With the same price at each place we have $\int_{-1}^1 u'(x)\,dx = u(1) - u(-1) = 2$, so
$$0 \le \int_{-1}^1 (u'(x) - 1)^2\,dx = \int_{-1}^1 u'(x)^2\,dx - 4 + 2 .$$
So each road costs at least $2$, and it costs $2$ only if $u'(x) = 1$ everywhere. The straight road is the cheapest, and there is no other.
:::

The better and better roads do not settle down to a road. They become steeper and steeper. If one looks at their graphs as forms, these tend to two level pieces with a wall between them, and this is not the graph of a function. If one measures by the greatest difference of the heights, they tend to nothing at all. The wall is not in the space of roads. All these better and better roads lie between the heights $-1$ and $1$. So we could have allowed only roads between these heights. Then *the space is bounded, and still something is missing*.

:::try bumps
Let $X$ be the set of all continuous functions on the numbers from $0$ to $1$ with values from $0$ to $1$. The distance of two functions is the greatest difference of their values. Give each function an umbrella with the radius $\frac12$. Show that finitely many are not enough.
+++ A hint
Find infinitely many functions, any two of which have the distance $1$.
+++ Ours
Let $f_n$ be $0$ outside the stretch from $\frac1{n+1}$ to $\frac1n$, and let it rise to $1$ in the middle of this stretch and fall again. Where one of these functions is not $0$, all others are $0$. So any two of them have the distance $1$. Under one umbrella with the radius $\frac12$ there can be at most one of them, for two functions under it are nearer to each other than $1$. So finitely many umbrellas cover only finitely many of the $f_n$.
:::

Here no function is missing. Let $f_1, f_2, \dots$ be functions of this set, and for each $\varepsilon > 0$ let there be an $N$ such that any two of the functions from number $N$ on have a distance less than $\varepsilon$. Then at each point the values tend to a number $f(x)$ from $0$ to $1$. Keep one function $f_n$ with $n \ge N$ and let the number of the other one grow. One sees that $f(x)$ and $f_n(x)$ differ by at most $\varepsilon$, for all $x$ with the same $n$. So the distances from $f$ tend to $0$. And near a point $f_N$ changes by less than $\varepsilon$, so $f$ changes by less than $3\varepsilon$. Hence $f$ is continuous too. And still finitely many umbrellas are not enough. In a space with ten coordinates, or a thousand, a bounded set has room for only finitely many points any two of which have at least the distance $1$. Among the functions there is room for infinitely many. The forms are different. They too can differ at infinitely many places, but on each squared paper there are only finitely many tables.

:::read R:dev.top.compact.three-forms.one-more-axis | What does compactness mean for a distance?
Two things together: nothing is missing, and for each radius finitely many balls are enough.
:::

# Your turn
@ One number, or one for each?

## Four problems

In each of them something is true for each, and one number is to be enough for all.

:::try candles
**Candles.** At each point $x$ of a street from $0$ to $1$ burns a candle. After $n$ hours its height is $f_n(x)$. At each hour the heights change along the street without jumps. No candle ever grows, and each one burns down: $f_n(x)$ tends to $0$ for each $x$. Show that there is an hour at which *all* candles are lower than one centimetre. What can happen if candles are allowed to grow?
+++ A hint
For each $x$ there is an hour $n(x)$ at which this candle is lower than a centimetre. What about its neighbours at the same hour?
+++ Ours
For each $x$ choose an hour $n(x)$ at which the candle at $x$ is lower than a centimetre. As the heights do not jump, the candles nearer to $x$ than some $r(x) > 0$ are lower than a centimetre at this hour too, and they remain so. Finitely many of these umbrellas cover the street. Let $N$ be the greatest of the finitely many hours that belong to them. Then at the hour $N$ all candles are lower than a centimetre.

*If candles may grow, it can fail.* Let $f_n$ be a peak of the height $10$ centimetres over the stretch from $\frac1{n+1}$ to $\frac1n$, and $0$ elsewhere. For each $x$ the heights $f_n(x)$ are $0$ from some hour on. But at each hour there is a candle with $10$ centimetres.
:::

:::try polynomials
**A short piece knows the whole.** A polynomial is at most $1$ in size on the numbers from $0$ to $\frac1{10}$. Nothing is said about its values further on. Show that there is one number $C$ such that *all* such polynomials of degree at most $10$ are at most $C$ in size on the numbers from $0$ to $1$. Is there such a number for the polynomials of all degrees together?
+++ A hint
A polynomial of degree at most $10$ is given by eleven numbers. Look first at those for which the sizes of the eleven coefficients add up to $1$.
+++ Ours
Let $m(p)$ be the greatest value of $|p(x)|$ on the numbers from $0$ to $\frac1{10}$. It is a continuous function of the eleven coefficients, since a small change of the coefficients changes all values only a little. The rows of coefficients whose sizes add up to $1$ form a closed and bounded set in the space with eleven coordinates. So $m$ has a *smallest* value $\mu$ there. (Apply the law to $-m$.) It is not $0$, for a polynomial that is $0$ on a whole stretch has infinitely many roots, so all its coefficients are $0$.

Now let $p$ be any polynomial of degree at most $10$, not $0$, with $m(p) \le 1$, and let $s$ be the sum of the sizes of its coefficients. Then $m\left(\frac ps\right) \ge \mu$, so $s\mu \le m(p) \le 1$. On the numbers from $0$ to $1$ we have $|p(x)| \le s \le \frac1\mu$. So $C = \frac1\mu$ is a bound.

*For all polynomials there is none.* The polynomial $(10x)^n$ is at most $1$ up to $\frac1{10}$, and at $x = 1$ it is $10^n$.
:::

:::try forbidden
**Unavoidable words.** Let $L$ be an infinite list of finite words made of zeros and ones. Suppose that each endless stream contains some word of the list. Show that finitely many words of the list are enough: each stream contains one of these finitely many. Which finitely many words are enough for the list $11,\ 00,\ 0101,\ 010101,\ \dots$?
+++ A hint
Ask a question about streams, and make it honest.
+++ Ours
Look at the places of the stream in their order, one by one. After $n$ looks compare the part seen with the first $n$ words of the list, and stop as soon as it contains one of them. By assumption this happens for each stream. For some word of the list, say the word number $i$, is completed at some place $p$, and after $n$ looks, where $n$ is the greater of $i$ and $p$, one stops at the latest. So the question is honest, and there is a number $N$ such that for each stream $N$ looks are enough. So each stream contains one of the first $N$ words of the list. They are enough.

In the example the first three words are enough. A stream without $11$ and $00$ alternates, so among its first five letters there is $0101$.
:::

Read it backwards. If each finite part of the list can be avoided, then the whole list can be avoided by a single stream. If no stream can avoid the whole list, then this has a finite reason: finitely many of its words are already too many.

:::read R:dev.top.finite.plane-colouring.seven-points | If any finitely many wishes can be granted, can all?
The same idea for wishes of every kind, and what it does for the colours of a plane.
:::

:::try colours
**Coloured numbers.** Each of the numbers $1, 2, 3, \dots$ is painted red, blue or green, in any way at all. Show that there are a colour and a number $d$ with the following property: for *each* $m$ there are $m$ numbers of this colour in increasing order, in which each is by at most $d$ larger than the one before. The same $d$ has to do for all $m$.
+++ A hint
The painting is an endless text with three letters. Take a calm text from it.
+++ Ours
Let $C$ be a calm text whose parts all occur in the painting. Let its first letter be red, say. As $C$ is calm, there is a number $d$ such that each stretch of $d$ letters of $C$ contains a red one. So in $C$ the distance from one red letter to the next is at most $d$.

Now let $m$ be given. A beginning of $C$ that is long enough contains $m$ red letters. This beginning is a part of the painting. So somewhere in the painting there are $m$ red numbers, each at most $d$ larger than the one before.
:::

It would be easy to find such a $d$ for each $m$. That the same $d$ is enough for all $m$ is a surprise, for nobody has said anything about the painting.

## Still open

*The smallest cover.* It exists, as we have seen. The best cover that is known has an area of about $0.8441$, and it comes from Philip Gibbs, who announced it in 2018. Peter Brass and Mehrbod Sharifi showed in 2005 that no cover has less than $0.832$. A [preprint of August 2026](https://arxiv.org/abs/2608.30538) by Ujjwal Mishra claims $0.8344$ instead. In between the smallest one is hidden.

*A blanket for a worm.* Leo Moser asked in 1966 for the smallest form that can hide every curve of the length $1$. Among the forms without dents there is a smallest one, by the same proof. For a worm can lie in a circle, so each of these forms contains a disc with the radius $\frac1{2\pi}$. It takes the place of the disc with the diameter $1$. In 2021 Chatchawan Panraksa and Wacharin Wichiramala showed that a slice of a disc with the radius $1$ and an angle of $30^\circ$ is enough, with an area of about $0.2618$. In a [preprint of September 2026](https://arxiv.org/abs/2609.21968) Ethan Keller claims that a form with four corners and an area of about $0.2463$ is enough, and that no form without dents below $0.239$ will do. Nobody knows the smallest one.

:::found
- The law of the endless branch, and why each game with the box of balls ends
- From each to all: if there are finitely many moves in each position and each play from the beginning ends, one number of steps is enough for all these plays
- A search through all endless streams that comes to an end
- Finitely many umbrellas cover the street, and what this says about derivatives
- For a continuous function on the street one distance is enough for all points
- On a compact set that is not empty a continuous real function has a greatest value
- From each sequence of forms one can select a part that settles down, so the best fence and the smallest cover exist
- Hidden in each endless text there is a calm one, and what this says about coloured numbers
- If each stream contains a word of a list, finitely many words of the list are enough
- What compactness does not give: the size of the number, and help in spaces where something can run away
:::

:::answer 3
**When is one number enough for all?** Read your earlier answers. What would you say now to Steiner, and what to somebody who asks you for the number?
:::

:::ours
From "for each there is a number" one may not conclude that there is a number for all. The numbers may grow without bound. Let us speak of numbers for which a larger one is always enough too. Then three things help. One comes to each case by steps, with only finitely many choices in each step. No endless row of steps leads to a case that is missing. And the number of a case is also enough for all cases that go along with it for long enough. Then one number is enough for all. For if none were, one could at each step choose a way on which none is enough. These steps lead to a case. It has a number, and from some step on this number is enough for all cases that are still on the way. This is a contradiction.

A space is called compact if finitely many of its umbrellas always suffice, whatever sizes they have. Let each case have a number that also serves the cases near enough to it. Then in a compact space that is not empty the greatest of finitely many of these numbers is enough for all. (If smaller numbers are the better ones, as with distances, take the smallest. If there are no cases at all, any number will do.) A street with both its ends is of this kind, and so are the endless rows of zeros and ones and the forms on a sheet of paper. If such a space is not empty, a continuous real function on it has a greatest value. So a proof that begins with "take the best one" is a proof there, if the quantity that is to be greatest is continuous.

There are three warnings. One missing point can be enough to spoil everything. If in one step there are infinitely many choices, all can be lost as well, as with the balls or with the functions on a stretch. And the law does not say how large the number is. To find that out is work of its own.
:::
