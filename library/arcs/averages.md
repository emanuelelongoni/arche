---
title: On average
question: What does the average know that none of its members knows?
subject: Mathematics
arc: averages
needs: >-
  To add and to divide, and to know what a chance is: a number from $0$ to $1$. In "The first digit" logarithms and complex numbers of size $1$ are used, and in "An ellipse" a matrix with two rows and the scalar product of two arrows. What is taken from elsewhere is linked where it is used.
---

Somebody has painted a tenth of the surface of a ball red. You do not know who, and you do not know why there. Inside the ball there is a cube, and its eight corners touch the ball. *Turn the cube until no corner is on red.*

[[toss|Turn it at random]] [[many|A hundred times]] [[painter|Another painter]]

It can be done. Turn the cube at random, again and again, and sooner or later there is almost surely a place for it. But could a cleverer painter prevent it?

There are infinitely many ways to paint a tenth of the surface, in one spot or in a thousand. Nobody can try them all. And yet one can know that no painter wins, without knowing how the cube has to be turned.

*The reason is an average.* The same reason works in counting, in number theory, for ellipses and in a city, and under the pictures stand the same three numbers: the smallest that has occurred, the average, and the largest. (Under the last picture the average is left out, because there the question is whether there is one.)

## The ball
@ How can one know that something is there without finding it?

[[#eight]]Turn the cube at random, so that no direction is preferred. Then each corner is as likely to be on red as the red part is large: its chance is $\tfrac1{10}$. So on average a corner counts for $\tfrac1{10}$, and eight corners for
$$8\cdot\tfrac1{10}=0.8 .$$
The corners are tied to one another by the cube. For the average that does not matter.

[[#less]]Now suppose that in every position at least one corner were on red. Then the number of red corners would never be below $1$, and its average would be at least $1$. But it is $0.8$. **So there is a position in which no corner is on red**, whoever has painted, as long as the red part has an area and it is less than an eighth of the surface. {cube}

[[find|Find one]] [[painter|Another painter]]

No position has $0.8$ red corners. The average is a number that does not occur, and it shows that another one does.

It also says how long one has to search. Positions with a red corner count at least $1$ each, so their chance is at most $0.8$. If one turns the cube $N$ times at random, each time without regard to the times before, the chance that a corner is on red every time is at most $0.8^N$. That becomes as small as one likes, but for no $N$ it is a promise. (The three numbers under the picture come from the turns at random alone. A position that you have looked for or pulled into place is not counted, because choosing would spoil the average. The paint is measured with $24\,000$ points. So for most of the painters it is a tenth only up to a small error.)

In this way Paul Erdős and others after him proved that there are networks, codes and colourings of which nobody had an example.

## Shadows
@ What does a body tell with all its shadows?

The sun stands straight above the ground, and a cube with edges of length $1$ hangs in the light. *Turn it, and look at its shadow.*

[[tumble|Turn it at random]] [[lots|A hundred times]] [[body|Another body]]

[[#hexagon]]The smallest shadow is a square with the area $1$. The largest is a regular hexagon with the area $\sqrt3$. {hexagon} And on average?

[[#face]]Take one face alone, a flat piece with the area $1$. If its normal makes the angle $\theta$ with the light, its shadow has the area $|\cos\theta|$. That is the height at which the tip of the normal stands above or below the middle of a ball of radius $1$. Now Archimedes knew that parallel cuts at equal distances divide the surface of a ball into equal parts. So at random the height is as likely to be in one part of the way from $-1$ to $1$ as in another of the same length. Without its sign it is $\tfrac12$ on average. {normal}

*So a flat piece has on average a shadow half as large as itself.* That holds for each piece, whatever its shape and wherever it sits.

[[#twice]]Now add the pieces. A body without dents has a light side and a dark side, and each covers the shadow once, apart from lines, which have no area. So the shadows of all faces together are twice the shadow of the body. The faces are tied to one another, and again it does not matter. The average of the sum is the sum of the averages:
$$2\cdot\text{shadow on average}=\tfrac12\cdot\text{surface}.$$
**The average shadow of a convex body with flat faces is a quarter of its surface.** {shadow} For the cube that is $\tfrac64$, one and a half. One can go from here to convex bodies with curved sides, and for a ball one sees it at once: its shadow is always $\pi r^2$, and its surface is $4\pi r^2$. The formula bears the name of [Augustin-Louis Cauchy](https://en.wikipedia.org/wiki/Crofton_formula).

The same count gives the smallest and the largest shadow of the cube. Let the light have the direction $(a,b,c)$ with $a^2+b^2+c^2=1$, measured along the edges. The faces come in three pairs, and the shadows of one face from each pair are $|a|$, $|b|$ and $|c|$. All six together are twice the shadow of the cube, so its area is $|a|+|b|+|c|$. The square of this is $1+2\left(|ab|+|bc|+|ca|\right)$. It is at least $1$, and it is $1$ only if the light falls along an edge. And since $2|ab|\le a^2+b^2$, and so on, it is at most $3$, and it is $3$ only if $|a|=|b|=|c|$. Then the light falls along a diagonal through the middle of the cube. Two corners throw their shadow on the same point, and the six others on the corners of a regular hexagon.

No single shadow knows the surface. A flat box and a cube can throw the same square.

## Hats
@ How many get their own hat back?

Some people have left their hats, and each gets one back at random. How many have their own again?

[[hats|Give them out]] [[often|A hundred times]] [[more|One person more]] [[fewer|One person less]]

If there are at least two people, it can happen that nobody has the right one, and it can always happen that everybody has. With more people it becomes less likely for each of them to be right. But there are more of them.

[[#own]]Each of $n$ people has the chance $\tfrac1n$ to get their own hat. So each counts for $\tfrac1n$ on average, and $n$ of them for $1$. **On average exactly one person has the right hat, whether there are three or three million.** {hats}

[[#orbits]]Something larger is behind this. Let a finite group move the elements of a finite set. If an element can be carried to $k$ places, itself included, then it is left alone by one move [in every $k$](R:dev.grp.actions.orbit-map.fibres-are-cosets). So on average over the moves it counts for $\tfrac1k$, and all $k$ of its places together count for $1$. *So the average number of elements that stay is the number of orbits.* {orbits} The hats can all be carried to each other, and they are one orbit.

With this one [counts necklaces and coloured cubes](R:dev.grp.actions.burnside.counting-orbits) without listing them.

## An ellipse
@ Is there a point of view from which all moves are turns?

The map $A$ sends the point $(x,y)$ to $(-y,\,x-y)$. After three times every point is back. That looks like a third of a full turn, but it is not one: *pull the point $v$*, and you see that $v$, $Av$ and $A^2v$ are in general not equally far from the middle.

[[map|Another map]]

[[#mean]]So take the average. Write $|v|$ for the usual length, and let the new length $\|v\|$ of an arrow be given by
$$\|v\|^2=\tfrac13\left(|v|^2+|Av|^2+|A^2v|^2\right).$$
What is the new length of $Av$? In the sum there now stand $|Av|^2$, $|A^2v|^2$ and $|A^3v|^2=|v|^2$. *The three have only changed places.* So $Av$ is as long as $v$. Written out, $\|v\|^2$ is $\tfrac43(x^2-xy+y^2)$. The points with one length greater than $0$ form an ellipse, and $A$ moves them round on it. {ellipse}

If one measures in this way, $A$ is a third of a turn. And it was not luck. **For every finite group of matrices with real numbers there is such a length, which all of them keep.** {kept} For two arrows $v$ and $w$ one takes the usual scalar product of $gv$ and $gw$, and then the average over all $g$ in the group. Call it $B(v,w)$. It is a scalar product again: $B(v,v)$ is an average of positive numbers if $v$ is not zero, and so it is positive. And $B(hv,hw)=B(v,w)$ for each $h$ in the group, because the $gh$ are the $g$ in another order. So for the new length all the matrices are turns or mirrorings, or, in more dimensions, made of such. A mirroring does not become a turn. Its determinant is $-1$ from every point of view.

[[#split]]With the length there come right angles. If all the matrices keep some subspace $U$, they also keep the one that is perpendicular to it in the new sense. {split} For let $w$ be perpendicular to $U$, and let $u$ be in $U$. Then $B(u,gw)=B(g^{-1}u,w)=0$, because $g^{-1}u$ is in $U$ too. If $U$ is neither zero nor everything, both subspaces have a smaller dimension, and one can go on with each of them. So if a finite group moves a space of finite dimension over the real numbers by linear maps, the space falls into pieces that all the maps keep and that cannot be divided further. Heinrich Maschke proved it at the end of the nineteenth century, and Eliakim Hastings Moore had found [the form that is kept](https://arxiv.org/abs/1910.13139).

One divides by $3$ here. Where $1+1+1=0$, this has no meaning, and over such numbers the pieces need not come apart. Take $A$ itself, and calculate with $0,1,2$ modulo $3$. There $(A-1)^2=0$, but $A\ne1$. So $A$ keeps the line $x+y=0$, point by point, and it keeps no other line. There is no second piece.

## Three sentences
@ What was used each time?

Here are seven numbers. *Pull at them.* The line is their average, the sum divided by seven.

[[shuffle|Let them change places]]

[[#three]]Three things can be said about it, and one sees all three at once.

- *Between.* The average is not below the smallest number and not above the largest.
- *Together.* If one has two lists and adds them place by place, the averages add up, however the lists are tied to each other.
- *Anyhow.* If the numbers change places, the average stays. {three}

They are all that was used. The cube needed *Together* for its eight corners, and *Between* at the end. The shadow needed *Together* for the faces and *Anyhow* for the turns: after a turn the random directions are as random as before. The hats needed *Together*. The ellipse needed *Anyhow*, and *Between* so that the length did not become zero.

[[#infinite]]But these were numbers in a finite list, or directions on a ball, where the average is an area. How is it with infinitely many numbers that nobody can add up? There one can turn the question round. Do not ask how an average is calculated. Ask whether there is one for which the three sentences are true.

Two of them need care first. *Between* now means: if no number is below $a$ and none above $b$, the average is not below $a$ and not above $b$. A smallest number there need not be. And *Anyhow* cannot mean every change of places. Suppose that it did, for all bounded lists $x_1,x_2,x_3,\dots$ Write $1$ at the even places and $0$ at the others. By a change of places this becomes every other list of zeros and ones that has infinitely many of both. So all these lists would have the same average $c$. But the lists for the even and the odd places add up to $1$ everywhere, and so do the three lists for the remainders $0$, $1$ and $2$ modulo $3$. By *Together* and *Between* we should have $2c=1$ and $3c=1$.

So one has to say which moves are allowed. Twice more we shall ask for an average. The first time the numbers are the values of a function at the points of a walk round a circle, and the only move is one step further. The functions are the continuous ones, those of arcs, and sums of these. The second time the numbers stand in the houses of a town, and the moves are four. Once the answer is yes, and once no.

## The first digit
@ Can one follow one thing instead of looking at all?

$$1,\,2,\,4,\,8,\,16,\,32,\,64,\,128,\,256,\,512,\,1024,\dots$$
How often does a power of two begin with a $1$?

[[double|Double it]] [[run|A thousand times]] [[start|From the beginning]]

One might say one time in nine, for there are nine digits. It is more than three times in ten.

[[#circle]]Take the logarithm to the base $10$. Doubling adds $\alpha=\log_{10}2\approx0.30103$. The first digit does not depend on the whole part. So bend the line from $0$ to $1$ into a circle. *Every doubling is a step of the same length $\alpha$ round the circle*, and the power begins with $1$ exactly if the point is on the arc from $0$ to $\alpha$, where $0$ belongs to the arc and $\alpha$ does not. For $2^0=1$ lies at $0$, and $2^1=2$ lies at $\alpha$. In the same way the digit $d$ has the arc from $\log_{10}d$ to $\log_{10}(d+1)$, with its beginning and without its end.

[[#wave]]How much of its time does the point spend there? No step ever brings it back to where it was, for $10^m=2^n$ is impossible with $n>0$. Let a wave with $k$ hills go round the circle, $k\ne0$, and take its average over the first $n$ places. With $z=e^{2\pi ik\alpha}$ this is
$$\frac{1+z+z^2+\dots+z^{n-1}}n,\qquad\text{at most }\frac2{n\,|1-z|}$$
in size, since the sum is $\frac{1-z^n}{1-z}$, and $z\ne1$. It tends to $0$, and $0$ is the average of the wave over the whole circle. {wave} For $k=0$ the wave is $1$ everywhere, and both averages are $1$. Now multiply finitely many waves by numbers and add them, with $k$ positive, negative or $0$. By *Together* the average of such a sum over the first $n$ places tends to its average over the circle. [Such sums come as close as one likes to every continuous function](/atom/ana.fourier.fejer) on the circle, everywhere at once. If the difference is nowhere greater than $\varepsilon$, neither average changes by more than $\varepsilon$. So the same holds for every continuous function.

An arc has the function that is $1$ on it and $0$ elsewhere, and this one jumps. But one can put it between two continuous functions, one below and one above, that differ from it only on short pieces at the two ends, where they rise and fall. Their averages differ by as little as one likes, and *Between* does the rest, whether the ends belong to the arc or not.

**So the average over time tends to the average over the circle: in the long run the point spends in each arc a share of the time equal to the length of the arc.** {weyl} A power of two begins with $1$ in about $30.1$ of $100$ cases, and with the digit $d$ in the share $\log_{10}\left(1+\tfrac1d\right)$. {digits} Hermann Weyl proved the theorem with these waves [in 1916](https://eudml.org/doc/158730).

[[#seven]]The first power that begins with $7$ is $2^{46}$. {seven} Before that there were five that begin with $8$. And yet in the long run $7$ is more frequent than $8$. Whoever looks at a short piece can be wrong for a long time.

In 1881 the astronomer Simon Newcomb wrote that in books of logarithms [the first pages wear out much faster than the last](https://www.ams.org/featurecolumn/archive/newcomb.html).

## The tree
@ Is there always an average?

[[#coins]]Now a town without end. From each house four streets lead away, to the right, to the left, up and down, and there is no way round: whoever walks without turning back never comes to the same house again. In each house lives somebody with one coin.

[[pass|Pass the coins]] [[back|Give them back]]

[[#rich]]Choose one house. *Everybody else gives their coin to the neighbour who lives nearer to it.* Then everybody else has given away one coin and got three. {ponzi} The one in the chosen house has given nothing, has even got four, and still has their own.

No coin was made. Nobody was cheated, and nobody waits for payment. Everybody has at least three times as much as before.

[[#none]]**So in this town there is no average that obeys the three sentences.** Suppose that there were one, for all bounded lists of numbers with one number in each house. *Anyhow* shall only mean this much: the average stays if all numbers move one house to the right, or all one to the left, or all up, or all down. Sort the coins by the street that they take. For each street, write in each house $1$ if its coin takes this street and $0$ if not. A last list has a $1$ only in the chosen house, whose coin stays. The five lists add up to $1$ in each house, so by *Together* and *Between* their averages add up to $1$. When the coins are passed, each of the first four lists moves by one house as a whole, in the direction of its street. By *Anyhow* the average of each stays. So afterwards the average is still $1$. But now every house has at least three coins, and by *Between* it is at least $3$. {nomean}

[[city|Try it in a city]] [[tree|Back to the tree]]

[[#city]]In a city with streets like squared paper this cannot be done. Let every coin go at most $k$ streets far, however cleverly. If everybody had at least two at the end, there would be at least $2n^2$ coins in a square of $n$ by $n$ houses. They come from a square of $n+2k$ by $n+2k$ houses, and that has only $(n+2k)^2$ coins. For large $n$ this is less than $2n^2$. {city} Here the edge of a large piece is small beside the piece. In the tree it is not: of all houses at most $n$ streets away from the chosen one, more than two thirds are exactly $n$ streets away, if $n$ is at least $1$. {rim}

John von Neumann asked in 1929 which groups have an average like this, [and they are called amenable](https://en.wikipedia.org/wiki/Amenable_group). The city belongs to one that does, with the shifts to the right and up. The tree belongs to one that does not, in which the two shifts obey no law. The same is behind a theorem of Stefan Banach and Alfred Tarski: [a ball can be cut into finitely many pieces from which two balls of the same size can be put together](/atom/grp.amenable.banach-tarski), by turning and shifting the pieces alone. At least one of the pieces is so scattered that it has no volume. For if each had one, the volumes would add up to that of one ball before the pieces are moved and to that of two balls afterwards, and moving a piece does not change its volume.

So an average is not always there. Where there is one, the three sentences gave a position of the cube, the surface of a body, a length, and the share of time that a point spends in an arc.

::steps
