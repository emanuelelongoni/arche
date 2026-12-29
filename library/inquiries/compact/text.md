title: One for all
question: When is one number enough for all?
design: compact
needs: sequences and their limits, continuous functions; derivatives and an integral in two tasks
colour: #80406a
form: chapters

# A box of balls
@ Must a game that always ends be over by a fixed time?

On each ball in a box stands a number, $1$ or $2$ or $3$ and so on. You play alone, and in each step you take one ball out. A ball with the number $1$ is thrown away. For a ball with a larger number you may put new balls into the box, *as many as you like*, but each of them must bear a smaller number than the one that you took out. For one ball with a $3$ you may put in a thousand balls with a $2$ and a million with a $1$.

The game is over when the box is empty.

:::piece balls
:::

*Try to play for ever.* The box becomes fuller and fuller, as long as you want it to.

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

*Proof.* Call a position *long* if for each number there is a play from it that lasts longer. Suppose that the beginning is long. It has finitely many next positions. If from each of them there were a bound for all plays, we could take the greatest of these bounds and add $1$, and the beginning would not be long. So one of the next positions is long. Go there. It has a long next position as well, and so on. In this way one plays for ever. But each play ends. $\square$

What was needed? *A finite number of numbers has a greatest one.* With infinitely many possible moves there would be infinitely many bounds, and these need not have a greatest one. Here lies the whole difference between the two rules for the balls.

# Every endless row
@ Can one search through infinitely many cases and be finished?

A *stream* is an endless row of zeros and ones, such as
$$0\,1\,0\,1\,0\,1\,0\,1\dots \qquad\text{or}\qquad 1\,1\,0\,0\,1\,0\,0\,1\dots$$
There are infinitely many streams, and each is infinitely long. Somebody asks a question that has the answer yes or no for each stream. *Is there a stream with the answer yes?* It seems that one would have to look for ever.

The questions are to be honest in one respect. Whoever answers one looks at the places of the stream, one after the other. Which place they look at next may depend on what they have seen. But for each stream they must be able to give the answer after finitely many looks.

:::piece search
:::

*Choose a question, and let it be asked again and again.* A place that nobody has looked at is left open. When the question looks at an open place, it is told $0$. If the answer is no, the last place at which it was told $0$ is changed to $1$, everything that came after it is forgotten, and the question is asked again. When there is nothing left to change, the search is over.

Whenever the search stops, it has told the truth about *all* streams, also about those that it has never seen.

:::try stops
Why does the search always stop? Show even more: for each honest question there is a number $N$ such that $N$ looks are enough for every stream.
+++ A hint
Think of it as a game. One player asks for places, and the other one says $0$ or $1$.
+++ Another hint
How many possible moves are there? What would an endless play be?
+++ Ours
A position of the game is what has been seen so far. The question says which place comes next (nobody needs to look at the same place twice), and there are two moves: the place holds $0$, or it holds $1$. The play ends when the question gives its answer.

Suppose that some play goes on for ever. Then infinitely many places have been given a $0$ or a $1$. Put these at their places in a stream, and put $0$ at all others. For this stream the question looks at one place after the other and never answers. But it is honest. So each play ends.

There are only two moves in each position. From each to all: there is a number $N$ such that all plays are over after at most $N$ looks. So there are at most $2^N$ plays. The search goes through them one by one and never meets the same play twice. So it stops.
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

This is remarkable. For questions about *whole numbers* nothing of this kind is possible: no procedure can decide for every two programs whether they give the same answer for all whole numbers. Yet the whole numbers are fewer than the streams, and each is finite. It is not the number of cases that counts.

:::try dishonest
"Is there a $1$ somewhere in the stream?" Why does the law say nothing here? Now take endless rows of *whole numbers* instead of zeros and ones. The question is: "look at the first number $n$, and then at the next $n$ places; are they all $0$?" Is this question honest? Is there an $N$?
+++ Ours
The first question is not honest. For the stream $0\,0\,0\dots$ one can look as long as one likes and never knows that no $1$ will come. A single stream spoils it.

The second question is honest: after $1 + n$ looks it has its answer. But $n$ can be any number, so there is no $N$. The law does not hold for rows of whole numbers. In a position of the game there are now infinitely many moves. It is the box of balls without the stricter rule.
:::

So there are two ways to lose the one number for all. *There may be a single case that has no number at all.* Or each case has one, and there are too many possibilities in one step.

# Umbrellas
@ When do finitely many of infinitely many people suffice?

A street is one kilometre long. At *each* of its points stands somebody with an open umbrella. The umbrellas may be of any size, some a metre wide, others less than a hair. It begins to rain. Everybody is dry, for each of them stands under their own umbrella. Now all but finitely many go home. Can those who stay be chosen so that the whole street is still dry?

:::piece umbrellas
:::

*Choose the sizes.* The street is cut in halves, the halves again, and so on, until in each piece stands somebody whose umbrella covers the piece.

:::try halves
Why does the cutting always stop?
+++ A hint
What would happen if it did not stop? You know the endless branch.
+++ Ours
Each piece that is not yet covered by one of its people is cut into two. So the pieces are a family with at most two children each. If the cutting never stopped, there would be an endless line of pieces, each one half of the piece before, and none covered by somebody in it.

The left ends of these pieces never go back and stay on the street. So they have a limit $c$, and $c$ lies in each of the pieces. At $c$ stands somebody too, and their umbrella reaches a distance $r > 0$ to both sides. But one of the pieces is shorter than $r$, and it contains $c$. So it lies under this umbrella, and there was no reason to cut it. This is a contradiction.
:::

:::law Umbrellas
Let each $x$ from $0$ to $1$ have a number $r(x) > 0$. Then the stretch from $0$ to $1$ can be cut into finitely many pieces such that in each piece there is an $x$ whose distance from all points of the piece is less than $r(x)$.
:::

It does not matter by what rule the numbers $r(x)$ are given, nor whether there is a rule. No number needs to be a bound from below for all of them.

:::try must
Let $r(\frac13) = \frac1{100}$, and let $r(x) = \frac12\left|x - \frac13\right|$ for all other $x$. Who has to stay in any case?
+++ Ours
The person at $\frac13$. The umbrella of $x \ne \frac13$ reaches only half as far as $\frac13$ is away. So nobody else can keep this point dry.

In this way one can force the choice of any one person. If somebody at $\frac13$ had no umbrella, $r(\frac13) = 0$, everything would fall apart: near $\frac13$ one would need infinitely many people. *Each* point has to do its part.
:::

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

:::try width
Over the street hang infinitely many awnings. Each is an interval without its ends, and each point of the street is under at least one of them. Show that the lengths of the awnings together are at least one kilometre. Now hang an awning over each *fraction* between $0$ and $1$. Can this be done with a total length of ten metres?
+++ A hint
Give each person an umbrella that lies completely under one awning.
+++ Another hint
The fractions can be written in a row: $\frac12, \frac13, \frac23, \frac14, \dots$
+++ Ours
Each point $x$ is under some awning. As the awning has no ends of its own, it covers all points nearer to $x$ than some $r(x) > 0$. Cut the street as in the law. Then each piece is under a single awning. The pieces that belong to the same awning do not overlap, so their lengths together are at most the length of this awning. Add up over the finitely many awnings that are used: the lengths of all pieces, that is one kilometre, are at most the lengths of these awnings together.

*For the fractions ten metres are enough.* Give the first one an awning of $5$ metres, the second one of $2.5$ metres, the third one of $1.25$ metres, and so on. Together this is at most $10$ metres. All fractions are dry, and they lie as close together as one likes. Yet by the first part the street is not covered. What is left open cannot even be covered with further awnings of less than $990$ metres.
:::

## The word for it

The street has two properties that we have used. It could be cut into finitely many small parts, again and again, and what closes in on itself closes in on *a point of the street*. Other sets have these properties too. For a closed and bounded set in the plane one cuts a square into four smaller ones, in space a cube into eight, and the proof is the same.

:::found
A set $X$ is *compact* if the following is true. Whatever number $r(x) > 0$ is given to each point $x$ of $X$, one can choose finitely many points of $X$ such that each point of $X$ has a distance less than $r(x)$ from one of the chosen points $x$.
:::

So [each closed and bounded set in the plane or in space is compact](A:top.compact.three-forms). The streams are compact as well, if one calls two streams near when they agree on a long beginning. In spaces without distances one speaks of coverings by open sets instead of umbrellas.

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

*Theorem. The largest whole number is $1$.* Proof. Let $n$ be the largest whole number. If $n$ were not $1$, then $n^2$ would be larger than $n$, and $n$ would not be the largest. So $n = 1$.

This [joke is due to Oskar Perron](https://susam.net/perrons-paradox.html). There is only one mistake in it, and it is in the word "let". Everything else is correct: a number other than $1$ is not the largest. Who laughs about it should look at the next proof.

## A fence

You have a fence of a given length and may enclose a piece of land with it. Which form gives the largest area? Jakob Steiner had an answer that everybody can follow. Suppose that we have the best form.

:::try convex
Show that the best form has no dent. More precisely, with any two of its points it contains the straight segment between them.
+++ Ours
If it has a dent, stretch a rope around the whole form. The rope encloses all of the form and also the dent, so it encloses more area. It is not longer than the fence, since on each stretch where it leaves the fence it takes the straight way. Enlarge the new form until the rope has the full length again. Then its area is larger still. So a form with a dent is not the best.
:::

Choose two points $A$ and $B$ of the fence that cut its length into halves. The segment $AB$ cuts the area into two parts.

:::try mirror
Show that the two parts have the same area, and that each of them, together with its mirror image in the line $AB$, is again a best form.
+++ Ours
If one part were larger, we could throw away the other one and put the mirror image of the larger part in its place. The fence would have the same length and the area would be larger. So the parts are equal. Then the form made of one part and its mirror image has the same length and the same area as the best form. So it is a best form too.
:::

Now look at one half. On its fence choose any point $P$. The segments $AP$ and $BP$ cut the half into a triangle and two sickles.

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

Suppose that in our half $\varphi$ is not a right angle. The half and its mirror image form a best form without dents. So at $A$ and at $B$ the half has angles of at most a right angle. Open or close the hinge a little towards the right angle. If this is little enough, the half still lies on one side of the line $AB$, and the sickles do not run into each other. So the half with its mirror image is a form with the same length of the fence and a larger area. This is a contradiction.

So from *each* point $P$ of the fence one sees $AB$ at a right angle. The points with this property form the circle over $AB$ as its diameter. So the best form is a circle.
:::

It is a wonderful proof. What does it prove? *A form that is not a circle is not the best.* Perron's proof has shown just as much: a number that is not $1$ is not the largest. When Dirichlet and others told Steiner that something was missing, he is said to have answered that it is obvious that there is a best form.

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
:::

For the whole numbers the proof breaks down where it must. Each number $n$ knows a better one, $n^2$ or $n + 1$. But no finite number of umbrellas covers all numbers.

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

*Two forms, and the squares that they meet.* Pull the second one until both have the same table. How far apart can they still be?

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

## The best form is there

:::try limit
Let forms without dents settle down to a form $K$. (*Without dents* means again: with two points they contain the segment between them.) Show that $K$ has no dents either.
+++ Ours
Let $p$ and $q$ be points of $K$, and $m$ a point of the segment between them. The chosen form $K_j$ has points $p_j$ and $q_j$ that tend to $p$ and $q$. The point $m_j$ that divides the segment from $p_j$ to $q_j$ in the same ratio lies in $K_j$ and tends to $m$. So there are points of $K$ as near to $m$ as one likes. As $K$ is closed, $m$ belongs to $K$.
:::

:::try squeeze
Let forms $K_j$ without dents settle down to $K$, and let $K$ contain a disc with the radius $r$ about the point $0$. For $0 < \lambda < 1$ let $\lambda K$ be the form $K$, reduced towards $0$ by the factor $\lambda$. Show: if $K$ and $K_j$ are nearer to each other than $\varepsilon$, and $\varepsilon < r$, then $K_j$ contains $\left(1 - \frac\varepsilon r\right)K$. Why does it follow that the areas and the lengths of the borders settle down as well?
+++ A hint
If a point $p$ does not lie in $K_j$, there is a line through $p$ with $K_j$ on one side of it. Walk from $p$ to the other side, at a right angle to the line, by a distance $\varepsilon$.
+++ Ours
Suppose that $p = \left(1 - \frac\varepsilon r\right)k$ with $k$ in $K$ does not lie in $K_j$. As $K_j$ is closed and has no dents, there is a line through $p$ such that $K_j$ lies strictly on one side of it. Let $q$ be the point that one reaches from $p$ by going a distance $\varepsilon$ to the other side, at a right angle to the line. Then $q = \left(1 - \frac\varepsilon r\right)k + \frac\varepsilon r\,d$, where $d$ has the distance $r$ from $0$. So $d$ lies in $K$, and $q$ divides the segment from $k$ to $d$. As $K$ has no dents, $q$ lies in $K$. But all points of $K_j$ are farther from $q$ than $\varepsilon$. This is a contradiction.

So for late $j$ the form $K_j$ contains $\lambda K$ with $\lambda$ as near to $1$ as one likes. For the same reason $K$ contains $\lambda K_j$, since $K_j$ contains a disc about $0$ with nearly the radius $r$. If one form without dents lies in another, its area is not larger and its border is not longer. (Cutting off a piece along a straight line makes the border shorter, and the inner form is the limit of such cuts.) So the area of $K_j$ is between $\lambda^2$ and $\lambda^{-2}$ times that of $K$, and the length of its border between $\lambda$ and $\lambda^{-1}$ times that of $K$.
:::

Now we can write the missing half. A fence of the length $1$ never encloses more than a square of the side $1$. So there is a least number $a$ that no enclosed area exceeds. Choose forms $K_1, K_2, \dots$ whose areas tend to $a$. We may assume that they have no dents, for as we have seen a rope around a form makes it only better. Shift them into one square. By the selection a part of them settles down to a form $K$ without dents.

Could $K$ be a mere segment or a point? Then the forms would be enclosed in thinner and thinner strips, and their areas would tend to $0$. But $a$ is not $0$. So $K$ contains a disc, and its area is $a$, and its border has the length $1$. *It is a best form.* By Steiner's proof it is a circle.

:::law The fence
Among all forms that one can enclose with a fence of the length $1$, the circle has the largest area, $\frac1{4\pi}$, and no other form has the same area.
:::

:::read R:dev.ana.fourier.isoperimetric.always-improve | The same theorem, seen by a different eye
There it is proved by splitting the fence into waves.
:::

The best form is there, and this time we also know it. It need not be so.

:::try cover
A *cover* is a form without dents that can hide every flat thing in which no two points are farther apart than $1$. (The thing may be turned, shifted and laid on its other side.) The square with the side $1$ is a cover, for a thing of this kind is at most $1$ wide in each direction. Show that among all covers there is one with the smallest area.
+++ A hint
A cover must hide the disc with the diameter $1$. How long can a cover be if its area is at most $1$?
+++ Another hint
Take covers whose areas tend to the least possible value, and select. Why is the limit a cover? For each thing there is a place in each of the covers.
+++ Ours
Let $a$ be the greatest number that no cover falls below with its area. Take covers $K_1, K_2, \dots$ with areas that tend to $a$, all of them at most $1$. Each contains a disc with the diameter $1$. Shift them so that it has its centre in $0$. If $K_j$ has a point at the distance $\ell$ from $0$, it contains the triangle with this point and the diameter of the disc at a right angle to the direction of the point. Its area is $\frac\ell2$, so $\ell \le 2$. So all covers lie in one square, and we can select: a part of them settles down to a form $K$ without dents. It contains the disc, for it is closed. So its area is the limit $a$.

*$K$ is a cover.* Let $M$ be a thing of the given kind. We may assume that it is closed. For each of the selected forms there is a movement $g_j$ that brings $M$ into $K_j$. A movement is given by an angle, a shift and the choice of a side. These shifts are bounded, as all forms lie in one square. So a part of the movements tends to a movement $g$. For each point $m$ of $M$ the points $g_j(m)$ of $K_j$ tend to $g(m)$. So $g(m)$ lies in $K$. So $g$ brings $M$ into $K$.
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

In the first two texts something strange happens. Whatever part you choose, there is a longest wait. In the third text this is not so.

:::found
An endless text is *calm* if for each of its parts there is a number $d$ such that every stretch of $d$ letters contains this part.
:::

In a calm text no part comes only once. Whoever has read some word in it can be sure to read it again and again, and never has to wait for longer than a fixed time.

:::try zeros
In the text $\ 0\,1\,0\,0\,1\,0\,0\,0\,1\,0\,0\,0\,0\,1\dots$ the stretches of zeros become longer and longer. Is it calm? Which calm texts can be made only of parts that occur in it?
+++ Ours
It is not calm. For the part $1$ there is no $d$, since there are stretches of zeros of each length.

Let a calm text have all its parts from the given one. If it contained a $1$, then for some $d$ each stretch of $d$ letters would contain a $1$. So it would contain a part $1\,0^m\,1$, that is, two ones with $m$ zeros between them. As it is calm, this part would come back, so some longer part would contain $1\,0^m\,1$ twice. But in the row above $1\,0^m\,1$ stands at most once, for each $m$. So there is no $1$. Only $0\,0\,0\,0\dots$ remains, and it is calm.
:::

So even in a restless text there is a calm one hidden. Is this always so?

:::law The calm text
Let an endless text be written with finitely many letters. Then there is a calm endless text, each part of which is a part of the given one.
:::

:::try calm
Prove it. Go through all finite words, one after the other, and forbid as many of them as possible.
+++ A hint
Let the words be $w_1, w_2, w_3, \dots$ Look at the endless texts whose parts all occur in the given text. If among them there is one without $w_1$, forbid $w_1$. If there is one that avoids all words forbidden so far, and $w_2$ too, forbid $w_2$. And so on.
+++ Another hint
Is there a text that avoids all forbidden words at the same time? Its beginnings form a family. How many children does a word have?
+++ Ours
Call an endless text *possible* if all its parts are parts of the given one. The given text itself is possible. Go through the words $w_1, w_2, \dots$ in turn. When it is the turn of $w_n$, there are possible texts that avoid all words forbidden so far. If one of them avoids $w_n$ as well, forbid $w_n$. So at each time there are still possible texts without forbidden words.

*There is a possible text $C$ that avoids all forbidden words.* Call a finite word good if it is a part of the given text and contains no forbidden word. There are good words of each length $m$. For only finitely many words have a length of at most $m$. When all of them have had their turn, take a possible text without the words forbidden up to then. Its first $m$ letters are a good word. A beginning of a good word is good. So the good words form a family: the children of a word are the good words with one letter more. Each has finitely many children, and the family is infinite. So there is an endless branch, and it is the text $C$.

*$C$ is calm.* Let $w$ be a part of $C$. So $w$ is not forbidden. When its turn came, there was no text without it. Suppose that in $C$ there are arbitrarily long stretches without $w$. The parts of $C$ that do not contain $w$ then form a family with members of each length, and its endless branch is a text $C'$. All parts of $C'$ are parts of $C$. So $C'$ is possible, avoids all forbidden words and does not contain $w$. Then $w$ would have been forbidden, a contradiction. So some length $d$ is so large that each stretch of $d$ letters of $C$ contains $w$.
:::

The endless branch was used twice, once to find the text, and once to find one number $d$ for all places. Now somebody colours the whole numbers.

:::try colours
Each of the numbers $1, 2, 3, \dots$ is painted red, blue or green, in any way at all. Show that there are a colour and a number $d$ with the following property: for *each* $m$ there are $m$ numbers of this colour in increasing order, in which each is by at most $d$ larger than the one before. The same $d$ has to do for all $m$.
+++ A hint
The painting is an endless text with three letters. Take a calm text from it.
+++ Ours
Let $C$ be a calm text whose parts all occur in the painting. Let its first letter be red, say. As $C$ is calm, there is a number $d$ such that each stretch of $d$ letters of $C$ contains a red one. So in $C$ the distance from one red letter to the next is at most $d$.

Now let $m$ be given. A beginning of $C$ that is long enough contains $m$ red letters. This beginning is a part of the painting. So somewhere in the painting there are $m$ red numbers, each at most $d$ larger than the one before.
:::

It would be easy to find such a $d$ for each $m$. For a painting in which nobody has thought of anything good, that the same $d$ is enough for all $m$ is a surprise. *A calm text pays the bill once and for all.*

# What the bound does not say
@ What does one get, and what does one not get?

We have found many numbers that are enough for all: $N$ steps, $N$ looks, a distance $d$. In no proof did we say how large they are.

:::try tower
Play with the balls under a new rule: *in step number $k$ you may put in at most $k$ balls.* So one may put in more and more. In the box is a single ball. Why is there, for each number on it, a bound for all games? Find a game that begins with a $3$ and lasts four steps, and one that begins with a $4$ and lasts fourteen. How long can one play at least with a $5$?
+++ A hint
Always put in as many balls as allowed, each with a number that is smaller by just $1$. Let $f_m(k)$ be the number of the next step if a ball with the number $m$ is taken out in step $k$, and then all its descendants. Then $f_1(k) = k + 1$.
+++ Another hint
In step $k$ the ball $m$ is replaced by $k$ balls with the number $m - 1$. So $f_m(k)$ comes from $k + 1$ by applying $f_{m-1}$ in all $k$ times. Find formulas for $f_2$ and $f_3$.
+++ Ours
In step $k$ there are finitely many possible moves, and each game ends. So there is a bound, *from each to all*.

If one applies $f_1$ to $k + 1$ in all $k$ times, one gets $f_2(k) = 2k + 1$. Applying $x \mapsto 2x + 1$ doubles $x + 1$. So
$$f_3(k) = 2^k(k + 2) - 1 .$$
The game begins with step $1$. From a $3$ we get $f_3(1) = 5$, that is four steps. From a $4$ we get $f_4(1) = f_3(2) = 15$, that is fourteen steps. From a $5$ we get
$$f_5(1) = f_4(2) = f_3(f_3(3)) = f_3(39) = 2^{39} \cdot 41 - 1 = 22\,539\,988\,369\,407 .$$
So one can play for more than twenty-two million million steps. With a step in each second this takes more than seven hundred thousand years.
:::

And with a $6$? Then $f_6(1) = f_5(2)$ is a number that cannot be written down with all its digits, not even with one digit on each atom of the earth. The game still ends, and there is still one number for all games. It is the *same proof* that gives $111$ in the first case and this monster in the last one.

So what one gets is that a number exists. One does not get the number. Whoever wants to know it has to look again, and more closely, at the case in hand.

## What runs away

Sometimes one does not get even this. Karl Weierstrass published the following in 1870, against a way of proving things that was in common use at the time.

A road is to lead from the point $(-1, -1)$ to the point $(1, 1)$. It is the graph of a function $u$ with a continuous derivative, or one of finitely many pieces of this kind. To build a slope costs money, but near the place $x = 0$ it is cheap. The cost is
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

The better and better roads do not settle down to a road. They become steeper and steeper, and what they tend to is a wall. The wall is not in the space of roads. All the roads lie between the heights $-1$ and $1$, so nothing runs away to infinity. *The space is bounded, and still something is missing.*

:::try bumps
Let $X$ be the set of all continuous functions on the numbers from $0$ to $1$ with values from $0$ to $1$. The distance of two functions is the greatest difference of their values. Give each function an umbrella with the radius $\frac12$. Show that finitely many are not enough.
+++ A hint
Find infinitely many functions, any two of which have the distance $1$.
+++ Ours
Let $f_n$ be $0$ outside the stretch from $\frac1{n+1}$ to $\frac1n$, and let it rise to $1$ in the middle of this stretch and fall again. Where one of these functions is not $0$, all others are $0$. So any two of them have the distance $1$. Under one umbrella with the radius $\frac12$ there can be at most one of them, for two functions under it are nearer to each other than $1$. So finitely many umbrellas cover only finitely many of the $f_n$.
:::

In a space with ten coordinates, or a thousand, a bounded closed set has only finitely many directions into which one can avoid the others. Among the functions there is always one more direction. So the space of forms was lucky. It has infinitely many places where forms may differ, but on each squared paper only finitely many of them count.

:::read R:dev.top.compact.three-forms.one-more-axis | What does compactness mean for a distance?
Two things together: nothing is missing, and for each radius finitely many balls are enough.
:::

# Your turn
@ One number, or one for each?

## Four problems

Each of them asks whether something that is true for each is true for all at once.

:::try candles
**Candles.** At each point $x$ of a street from $0$ to $1$ burns a candle. After $n$ hours its height is $f_n(x)$. At each hour the heights change along the street without jumps. No candle ever grows, and each one burns down: $f_n(x)$ tends to $0$ for each $x$. Show that there is an hour at which *all* candles are lower than one centimetre. What can happen if candles are allowed to grow?
+++ A hint
For each $x$ there is an hour $n(x)$ at which this candle is lower than a centimetre. What about its neighbours at the same hour?
+++ Ours
For each $x$ choose an hour $n(x)$ at which the candle at $x$ is lower than a centimetre. As the heights do not jump, the candles nearer to $x$ than some $r(x) > 0$ are lower than a centimetre at this hour too, and they remain so. Finitely many of these umbrellas cover the street. Let $N$ be the greatest of the finitely many hours that belong to them. Then at the hour $N$ all candles are lower than a centimetre.

*If candles may grow, it can fail.* Let $f_n$ be a peak of the height $10$ centimetres over the stretch from $\frac1{n+1}$ to $\frac1n$, and $0$ elsewhere. For each $x$ the heights $f_n(x)$ are $0$ from some hour on. But at each hour there is a candle with $10$ centimetres.
:::

:::try polynomials
**A short piece knows the whole.** A polynomial is at most $1$ in size on the numbers from $0$ to $\frac1{10}$. How large can it be on the numbers from $0$ to $1$? Show that there is one number $C$ that is a bound for *all* such polynomials of degree at most $10$. Is there one for all polynomials?
+++ A hint
A polynomial of degree at most $10$ is given by eleven numbers. Look first at those for which the sizes of the eleven coefficients add up to $1$.
+++ Ours
Let $m(p)$ be the greatest value of $|p(x)|$ on the numbers from $0$ to $\frac1{10}$. It is a continuous function of the eleven coefficients, since a small change of the coefficients changes all values only a little. The rows of coefficients whose sizes add up to $1$ form a closed and bounded set in the space with eleven coordinates. So $m$ has a *smallest* value $\mu$ there. (Apply the law to $-m$.) It is not $0$, for a polynomial that is $0$ on a whole stretch has infinitely many roots, so all its coefficients are $0$.

Now let $p$ be any polynomial of degree at most $10$, not $0$, with $m(p) \le 1$, and let $s$ be the sum of the sizes of its coefficients. Then $m\left(\frac ps\right) \ge \mu$, so $s\mu \le m(p) \le 1$. On the numbers from $0$ to $1$ we have $|p(x)| \le s \le \frac1\mu$. So $C = \frac1\mu$ is a bound.

*For all polynomials there is none.* The polynomial $(10x)^n$ is at most $1$ up to $\frac1{10}$, and at $x = 1$ it is $10^n$.
:::

:::try forbidden
**Unavoidable words.** Let $L$ be an infinite list of finite words made of zeros and ones. Suppose that each endless stream contains some word of the list. Show that finitely many words of the list are enough: each stream contains one of these finitely many. Can this be said of a list like $11,\ 00,\ 0101,\ 010101,\ \dots$?
+++ A hint
Ask a question about streams, and make it honest.
+++ Ours
Ask of a stream: "at which place is the first word of the list completed?" Look at the places of the stream in their order, one by one, and stop as soon as the part seen contains a word of the list. By assumption this happens for each stream. So there is a number $N$ such that for each stream $N$ looks are enough. So each word of the length $N$ contains a word of the list, and this word has at most the length $N$. The list contains only finitely many words of such a length. They are enough.

In the example the first three words are enough. A stream without $11$ and $00$ alternates, so among its first five letters there is $0101$.
:::

:::try triangle
**A triangle in a form.** Let $K$ be a form without dents that contains a disc. Show that $K$ contains a triangle whose area is at least a quarter of the area of $K$.
+++ A hint
Among all triangles in $K$ take the best one. Why is it there? Draw through each corner the line parallel to the opposite side.
+++ Ours
*The best triangle is there.* A triangle in $K$ is a row of three points of $K$, that is of six coordinates. These rows form a closed and bounded set, so a compact one. (Flat triangles are allowed, with the area $0$.) The area is a continuous function. So there is a triangle $ABC$ in $K$ with the largest area. It is not $0$, because $K$ contains a disc.

Draw through $C$ the line parallel to $AB$. If $K$ had a point $D$ beyond this line, the triangle $ABD$ would have the same base and a greater height than $ABC$, so a larger area. So $K$ lies on the side of the line on which $AB$ lies. The same is true for the parallels through $A$ and $B$. The three parallels form a large triangle, and it contains $K$. The triangle $ABC$ cuts it into four equal ones. So the area of $K$ is at most four times that of $ABC$.
:::

## Still open

*The smallest cover.* It exists, as we have seen. The best cover that is known has an area of about $0.8441$, and it comes from Philip Gibbs, who announced it in 2018. Peter Brass and Mehrbod Sharifi showed in 2005 that no cover has less than $0.832$. In between the smallest one is hidden.

*A blanket for a worm.* Leo Moser asked in 1966 for the smallest form that can hide every curve of the length $1$. Among the forms without dents there is a smallest one, for the same reason. In 2021 Chatchawan Panraksa and Wacharin Wichiramala showed that a slice of a disc with the radius $1$ and an angle of $30^\circ$ is enough, with an area of about $0.2618$. It is known that no form without dents below $0.2322$ will do. Nobody knows the smallest one.

:::found
- The law of the endless branch, and why each game with the box of balls ends
- From each to all: where there are finitely many moves, one number of steps is enough for all plays
- A search through all endless streams that comes to an end
- Finitely many umbrellas cover the street, and what this says about derivatives and about awnings
- On a compact set a continuous function has a greatest value
- From each sequence of forms one can select a part that settles down, so the best fence and the smallest cover exist
- Hidden in each endless text there is a calm one, and what this says about coloured numbers
- What compactness does not give: the size of the number, and help in spaces where something can run away
:::

:::answer 3
**When is one number enough for all?** Read your earlier answers. What would you say now to Steiner, and what to somebody who asks you for the number?
:::

:::ours
From "for each there is a number" one may not conclude that there is a number for all. The numbers may grow without bound. But if one can come to each case by steps, and in each step there are only finitely many choices, and no endless row of steps leads to a case that is missing, then one number is enough. For if none were, one could at each step choose a way on which none is enough, and at the end of these steps there would stand a case without any number.

A space with this property is called compact. A street with both its ends is of this kind, and so are the endless rows of zeros and ones and the forms on a sheet of paper. In such a space finitely many of infinitely many umbrellas suffice, a continuous function has a greatest value, and a proof that begins with "take the best one" is a proof.

There are three warnings. One missing point is enough to spoil everything. If in one step there are infinitely many choices, all is lost as well, as with the balls or with the functions on a stretch. And the number that one gets has no size. One knows that it is there, and not more. The rest is work.
:::
