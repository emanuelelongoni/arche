---
title: From both sides
question: How can one know that nothing is better?
subject: Mathematics
arc: best
needs: >-
  Very little is needed: to add, to read a table, and once the inequality of Cauchy and Schwarz, which bounds a sum of products by two sums of squares. In two places it is used that a continuous function has a greatest and a smallest value on a closed and bounded set of the plane, or of a space of finite dimension, if the set is not empty.
---

Lay dominoes on the board. Each covers two squares side by side, and no two may overlap. *Press a square near the edge it shares with its neighbour.*

[[more|Is there room for more?]] [[bare|Clear the board]]

You will probably get to nine, ten or eleven. Can one lay twelve? There are $24$ squares, $12$ dark and $12$ light. If you try for an hour and fail, you know that you have failed, and nothing else.

To show that something is possible, one does it. But how does one show that nothing better is possible? There is one answer for dominoes, threads, water, electric current, walls and games. *Whoever wants the best has an opponent on the other side, who wants something else. When the two meet, both are finished.*

The two sides stand under every picture. Red comes from below, and blue from above.

## Dominoes
@ What does the other side do here?

[[#marks]]The opponent lays no dominoes. They mark squares, and only one thing is asked of them: *wherever a domino could lie, at least one of its two squares is marked.*

Then each domino on the board has a mark of its own. So there are never more dominoes than marks, whoever laid the ones and made the others. If there is ever the same number of both, there cannot be more dominoes, and there cannot be fewer marks.

[[more|Is there room for more?]] [[bare|Clear the board]]

[[#konig]]**The largest number of dominoes is the smallest number of marks**, on every board. Dénes Kőnig proved it in 1931.

*Proof.* Let some dominoes lie. Begin at every dark square that is bare, and walk. From a dark square step to any light neighbour. From a light square that is covered, step to the other end of its domino, which is dark again. Note all the squares that one can reach.

*Is one of them a light square that is bare?* Then take a shortest walk to it. Its steps are in turn free and covered by a domino, and the first and the last are free. Take up the dominoes on the walk, and lay new ones on its free steps. That makes one more. The button does this.

*Is there none?* Then mark the light squares that were reached, and the dark ones that were not. Where a domino could lie, there is a mark: if its dark square was reached, then so was the light one. And each mark lies under a domino, for every bare dark square was reached, and no bare light one was. No domino has two marks: if its light square was reached, so was its dark one. So there are as many marks as dominoes. $\square$ {konig}

On this board the eleven marks say what an hour of trying could not.

## Threads
@ What is the other side of a shortest way?

[[#way]]Seven knots are joined by threads, and the numbers are the lengths. You look for the shortest way from $A$ to $B$. *Press one knot after another to walk.*

[[lift|Lift the net at A]] [[lay|Lay it down]] [[back|Walk again]]

The opponent gives each knot a height. They must obey one rule: *the ends of a thread of length $\ell$ differ in height by at most $\ell$.* Then on any way from $A$ to $B$ one goes down by at most its length. So the difference in height between $A$ and $B$ is never greater than the length of a way.

[[#hang]]And now take the net by the knot $A$ and lift it. What will it do, if the threads do not catch in one another? Each knot sinks until a row of taut threads holds it. That is what one expects of a net, and it can be checked without one. *Let the depth of each knot be the length of the shortest way from $A$ to it.* These depths obey the rule. For if $u$ and $v$ are joined by a thread of length $\ell$, one can go to $u$ and then along the thread, so $v$ is at most $\ell$ deeper than $u$, and just so the other way round. So all knots can be at these depths at once, one below the other on a vertical line, with some of the threads slack. (The picture puts them side by side, so that one can see them.) And no knot can be deeper, for the rule holds along every way from $A$. **So the shortest way is as long as the greatest difference in height.** {way} The last thread of a shortest way is taut, and so is the one before it. Climb from $B$ along taut threads, and you have it.

[[lift|Lift the net at A]] [[lay|Lay it down]]

The one side looks for something short, and the other for something high. Nobody told the net to find the shortest way. It fell.

## Water
@ Where is the narrow place?

[[#pipes]]The same net, and the numbers are the same. But now they are the widths of pipes, and in each pipe at most so much water can flow, in either direction. At every knot except $A$ and $B$ as much flows out as in. How much can go from $A$ to $B$?

[[pump|Send more water]] [[empty|Stop the water]]

[[#side]]The opponent draws a border. They decide for each knot on which side it lies, with $A$ on the one side and $B$ on the other. *Press the knots to move them across.* All the water has to cross the border. So there is never more than all the pipes that cross it can carry together.

[[#full]]**The greatest flow is the smallest border.** Lester Ford and Delbert Fulkerson published this theorem in 1956.

*Proof.* Let water flow. Begin at $A$, and go through every pipe that could carry more in the direction in which you go. (If water comes towards you, one can hold some of it back, and that counts as well.) *Can one get to $B$ like this?* Then along this way more can be sent. *If not*, draw the border round all the knots that were reached. Every pipe across it is full, outwards. So as much water flows as the border can carry. It remains to see that one comes to an end. Begin without water, and send each time as much more as the narrowest place on the way allows. The widths are whole numbers, so all flows stay whole, and each step sends at least $1$ more. That can happen only finitely often. $\square$ {flow}

You have seen this proof before. Take pipes in which water may flow in one direction only. The proof stays the same, but to a border one counts only the pipes that lead out across it. Lay a pipe of width $1$ from a source to each dark square, and one from each light square to a drain. From each dark square lay a pipe to every light one beside it, and make it so wide that it never matters, say $100$. If the water flows in whole units, each dark square passes on at most one, and each light square takes at most one. So the units between them are dominoes. A walk that makes room for one more is a way on which more can be sent. And no wide pipe leads out across a narrowest border. It pays for the dark squares on the far side and for the light ones on the near side, and these are the marks: if a place for a domino had none, a wide pipe would cross the border there.

## One line
@ Why can the two sides never pass each other?

[[#slope]]Twice somebody had a way or a flow, and somebody else had heights or a border. Both times it was clear at once that the one is at most the other. There is one reason for it.

The picture shows a net on a slope. Water flows through it, $F$ in all from $A$ to $B$, and at each knot in between as much goes out as comes in. The heights are arbitrary. Let $D$ be the height of $A$ above $B$. On each thread multiply the flow by the drop in height in its direction, and add. *Pull the knots up and down.*

[[other|Another flow]]

$$\sum_{\text{threads}}\text{flow}\cdot\text{drop}\;=\;F\cdot D .$$

[[#sum]]**As long as the water, $A$ and $B$ stay as they are, the sum does not change, wherever the knots in between are.** {line} For collect it knot by knot. The height of a knot is counted once for each unit that flows out of it, and is taken off once for each unit that flows in. At a knot in between, this cancels. At $A$ it leaves $F$ times the height of $A$, and at $B$ it takes off $F$ times the height of $B$.

Now read off what we had.

- *Threads.* A way is a flow with $F=1$, and no drop is greater than the length. So $D$ is at most the length of the way.
- *Water.* Give the knots on the side of $A$ the height $1$ and the others the height $0$. Then $D=1$, and there is a drop only at the border. So $F$ is what flows across the border, and that is at most its width.

So a flow and a system of heights are the two sides of one product. Each of them can be used to test the other.

## Current
@ What if one side cannot reach the other?

[[#ohm]]Once more the same net. Now it is made of wires, and the numbers say how well they conduct: through a wire of conductance $w$ flows $w$ times the drop in voltage between its ends. Between $A$ and $B$ there is one volt. How well does the whole net conduct?

[[settle|Let everything settle]] [[stir|Stir it up]]

One can come from above. Give the knots any voltages, with $1$ at $A$ and $0$ at $B$, and compute the power
$$P=\sum w\cdot\text{drop}^2 .$$
One can come from below. Send a current of total strength $1$ through the net in any way, as long as nothing is lost at a knot, and compute
$$Q=\sum\frac{\text{flow}^2}{w} .$$

[[#squeeze]]*Then $\frac1Q$ is at most $P$, whatever one has chosen.* For by the one line, and because the square of a sum of products is at most the product of the two sums of squares (Cauchy and Schwarz),
$$\begin{aligned}1&=\sum\text{flow}\cdot\text{drop}\\[2pt] &=\sum\frac{\text{flow}}{\sqrt w}\cdot\sqrt w\,\text{drop}\;\le\;\sqrt{Q\,P} .\end{aligned}$$
Press a knot, and it takes the voltage with which $P$ is smallest: the mean of its neighbours, weighted with the conductances. Press a loop, and a current runs round it that makes $Q$ as small as this loop can. (If the other voltages stay, $P$ depends on $x$, the one at the knot, as $\sum w\,(x-v)^2$ does, where $v$ runs through the neighbours. That is smallest at the weighted mean. If a current $x$ is added round a loop, $Q$ depends on it as $\sum(f\pm x)^2/w$ does, with the flows $f$ on the threads of the loop. That has a smallest value too.) {squeeze} *Knots push the blue number down, and loops push the red one up.*

[[#meet]]**The two sides meet in the conductance of the net.** Suppose that every knot in between has the weighted mean of its neighbours. Then the currents $w\cdot\text{drop}$ lose nothing at the knots. Let $C$ be their total strength. By the one line, applied to this current and these voltages, $P=\sum w\cdot\text{drop}\cdot\text{drop}=C$. It is not $0$, for somewhere between $A$ and $B$ there is a drop. Divide the current by $C$, and it has strength $1$ and $Q=\frac P{C^2}=\frac1C$. So $\frac1Q=P=C$.

And there are such voltages. They are given by as many linear equations as there are knots in between. If one puts the voltage $0$ at $A$ and at $B$, only zeros solve them: the greatest value can be a mean of its neighbours only if they all have it too, and so on up to $A$ or $B$, so it is $0$, and the same holds for the smallest. And if the equations with zeros on the right have [no other solution](R:dev.lin.systems.how-many-solutions), then as many equations as unknowns can always be solved, in one way. {meet}

So even whoever stops early knows how far they may be from the truth. It lies between the two numbers. (Below the picture the red one is rounded down and the blue one up, so that this stays true of what you read. When they differ by less than a millionth, the sign $\approx$ stands before the number that both come close to.)

## A wall
@ What is nearest?

[[#rope]]No net any more. There is a garden, and you stand at the point $p$ outside it. The garden is *convex*: with any two of its points it contains all between them. Its edge belongs to it. How far is it to the garden?

You lay a rope from $p$ into the garden, and its length is a number from above. *Drag its end.* The opponent builds a straight wall between you and the garden, with the whole garden on the far side, and measures how far $p$ is from the wall. *Turn the wall.* The rope has to get through the wall. So it is at least as long as that.

[[#perp]]**The shortest rope is as long as the farthest wall.**

*Proof.* There is a point $q$ of the garden that is nearest to $p$. For take any point of the garden. Only what is no farther from $p$ than this one matters. That is a closed and bounded set, and on it the distance has a smallest value. Build the wall through $q$, at a right angle to the rope. Suppose that a point $k$ of the garden stood on this side of it. Then the segment from $q$ to $k$ would leave $q$ at an angle of less than $90^\circ$ to the rope, and at its beginning it would come nearer to $p$. But it lies in the garden, and $q$ was nearest. So the wall has the whole garden behind it, and its distance from $p$ is the length of the rope. $\square$ {rope}

The same holds in space, and for coordinates of any number. If there is a subspace in place of the garden, this is [the shadow of a stick](R:dev.lin.nearest.shadow.stick-and-table). And let there be two convex sets that are not empty and have no common point, both closed and one of them bounded. The distance to the other set has a smallest value on the bounded one, so there is a shortest rope from the one to the other. It stands at a right angle to a wall at either end, by the same proof. Put a wall between these two, halfway, and it touches neither set. {between} If neither is bounded, there need not be a shortest rope, nor [a wall that keeps clear of both](R:dev.geo.between.wall.sea-and-garden).

## Two players
@ What if the opponent is really there?

[[#table]]You choose one of two rows, and I choose one of four columns, both in secret. The table says what I then pay you. If I knew your choice, I would choose badly for you, and you would do the same to me. So we both leave it to chance. You fix how often you choose each row, and I fix it for my columns, and then each of us draws by our own shares, independently of the other.

Draw each column as a point: to the right what I pay if you choose the first row, and upwards what I pay for the second. *My mixtures are the points of the shape between them.* If I mix as the point $x=(x_1,x_2)$ says, then on average you get at most the larger of $x_1$ and $x_2$. *Drag the blue point.*

[[deal|Another table]]

*Your mixtures are directions.* If you choose the rows in the shares $s_1$ and $s_2$, a point $c$ brings you $s_1c_1+s_2c_2$. All points that bring you equally much lie on a line. Push this line from below against the shape. At least what it says there you will get on average, whatever I do. *Turn the red line.*

So what you can be sure of is never more than what I can hold you to. For if you play your mixture and I play mine, there is one number, $s_1x_1+s_2x_2$. It is at least what your line says, and at most the larger of $x_1$ and $x_2$.

[[#corner]]**With the best mixtures the two are equal.** John von Neumann proved it in 1928.

*Proof.* My shape is closed and bounded. So among its points there is one whose larger coordinate is as small as possible. Let this coordinate be $t$. It is the smallest number to which I can hold you: there is a point in my shape with both coordinates at most $t$, and for no $t'<t$ is there one. Take such a $t'$. The corner of all points with both coordinates at most $t'$ has nothing in common with my shape. So a wall fits between them. That is, there are numbers $s_1,s_2$, not both $0$, such that $s_1c_1+s_2c_2$ is larger for every point $c$ of my shape than for every point of the corner. Neither of them is negative, for in the corner one can go as far to the left and as far down as one likes. So we can divide them by their sum, and they are shares. Compare with the point $(t',t')$ of the corner: against every column you get more than $t'$ on average.

So for each $t'<t$ you have a mixture that is good for more than $t'$. What a mixture guarantees is the smallest of finitely many numbers $s_1c_1+s_2c_2$, one for each column. So it depends continuously on the shares, and there is a best mixture. It guarantees at least every $t'<t$, and so it guarantees $t$. $\square$

So your best mixture is a wall too, between my shape and the corner that belongs to $t$ itself. There the two sides may touch. With more rows it is the same proof in more dimensions. {players}

## Where they do not meet
@ Is there always an other side?

[[#three]]Three squares, each beside both of the others, as they can lie on a corner of a cube. One domino fits. But one mark is not enough, for the place between the two other squares would have none. It takes two. So one side stops at $1$ and the other at $2$.

Where did the proof of Kőnig break? It needed dark and light squares, and here there is no such colouring.

[[halves|Allow halves]] [[wholes|Only whole ones]]

There are two ways out. *One can allow halves*, and all other parts that are not negative. The parts of dominoes that lie on one square may add up to at most $1$, and the marks at the two ends of each place must add up to at least $1$. The marks are still never fewer: if each part of a domino is multiplied by the sum of the two marks at its ends, it does not become smaller, and collected square by square the sum is at most that of all marks. Now three half dominoes, one in each place, and half a mark on each square make $\frac32$ on both sides. {triangle} With such parts the two sides always meet, on every such picture. And there is [a more general law](/atom/geo.convex.duality). Look for the greatest value of a linear expression in finitely many numbers that obey finitely many linear inequalities, each with $\le$ or $\ge$. If there are such numbers at all, and the expression cannot become as large as one likes, then an opponent of the same kind reaches the same value. That is the duality of linear programming, and it can be proved with the wall. {duality}

*Or one can look for a better opponent.* Take away some squares, say $s$ of them, and suppose that what remains falls into pieces, of which $o$ have an odd number of squares. In each odd piece a square stays bare, unless a domino joins it to one of the squares taken away. So at least $o-s$ squares stay bare. {bare} With the three squares one takes away none, and there is one odd piece. And [there is always a choice for which this number is exactly reached](/atom/comb.matchings.deficiency). {berge} Claude Berge proved it in 1958, after [a theorem of William Tutte](/atom/comb.matchings.tutte).

And sometimes nobody knows an opponent. Take many towns, with distances that are whole numbers, and ask for a round trip through all of them that is no longer than a given length. If there is one, whoever has found it can show it, and everybody can check it quickly. But if there is none, no kind of proof is known that would always be short and quick to check. (Short and quick means here: bounded by a fixed power of the length of the question, with all numbers written in digits.) Whether there is one is an open question. As the round trip is among the hardest questions of its kind, NP, it is [the question whether NP equals coNP](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf).

::steps
