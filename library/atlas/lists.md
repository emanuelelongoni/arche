---
title: The same short list
question: Why does one list answer so many questions?
subject: Mathematics
turn: lists
needs: >-
  You need sums of squares, and that a continuous function on a sphere in any dimension has a smallest value. Under "The solids" you need to know [how a group splits a set into orbits](R:dev.grp.actions.decomposition-into-orbits.pieces). Under "Matrices" and "Maps" you need vectors and matrices, and once a field with finitely many elements.
---

Here are knots joined by threads, with a number on each. *Press a red number, one that is below zero.* It loses its minus, and each of its neighbours has to pay as much. If the number was $-3$, it becomes $3$, and every neighbour gets $3$ less.

[[play|Play for me]] [[deal|Other numbers]]

So you mend one place and damage the places beside it. When no number is below zero, the game is over. Does it come to an end?

That depends on the net. (Our nets have finitely many knots and hang together. No thread goes from a knot to itself, and between two knots there is at most one, unless we say otherwise. If a net falls into pieces, each piece is a game of its own.) For some nets it always ends, however the numbers are and however you play. For others it can go on for ever. The nets for which it always ends make a short list. This list has been found again in the study of solids, of matrices, of pictures made of maps, and of the closest packing of balls, by people who were not looking for it.

An atlas has no first page. One opens it with a question and turns every map to it. This page puts one question to all of mathematics: *which list appears?*

## A scale
@ How can one be sure that a game never ends?

[[#scale]]In the picture each knot has a weight too, the small yellow number. The weights are chosen so that they *balance*. That means: all of them are greater than zero, and

*twice the weight of a knot is the sum of the weights of its neighbours.*

[[ring|A ring]] [[cross|A cross]] [[long|A long fork]] [[six|3, 3, 3]] [[seven|2, 4, 4]] [[eight|2, 3, 6]]

Multiply each number by its weight, and add. *This sum never changes.* For press a knot of weight $w$ with the number $-t$. It gains $2t$, so the sum gains $2tw$. Its neighbours lose $t$ each, so the sum loses $t$ times the weights of the neighbours, and that is $2tw$ as well.

[[#never]]Now begin with $-1$ on one knot and $0$ on the others. The sum is below zero, and it stays below zero. So there is always a number below zero, and **the game never ends**.

All these nets are balanced. The *ring* has the weight $1$ everywhere. The *cross* has $2$ in the middle and $1$ at its four ends. The *long fork* has two ends of weight $1$ at each end of a path of weight $2$, and the path may have any length. The last three have three arms. We count the knots of each arm, always with the middle knot, and so they are called $3,3,3$ and $2,4,4$ and $2,3,6$.

*And if a net contains one of these, with more knots or threads besides, the game need not end there either.* Weigh only the knots of the part. If one of them is pressed, the part gains at most what it loses, for there may be more threads than before. If another knot is pressed, the part loses or stays as it is. So a sum below zero stays below zero. {never}

## What is left
@ Which nets contain none of them?

Take a net that hangs together, in which two knots are joined by at most one thread. Suppose that it contains no balanced net of the last section.

[[#left]]It contains no ring. So it branches like a tree. No knot has four neighbours, for that would be the cross. At most one knot has three neighbours, for two of them, with the path between them, make a long fork.

If no knot has three neighbours, the net is a chain. Otherwise there are three arms with $p\le q\le r$ knots, counted with the middle. They do not all have three knots or more, because of $3,3,3$. So $p=2$. If $q$ and $r$ were both at least $4$, there would be $2,4,4$. So $q$ is $2$ or $3$. If $q=2$, then $r$ may be any number. If $q=3$, then $r\le5$, because of $2,3,6$.

*That is the list:* the chains, the forks $2,2,r$, and the three nets $2,3,3$ and $2,3,4$ and $2,3,5$. {left} It is usual to call them $A_n$, $D_n$, $E_6$, $E_7$ and $E_8$, where the small number counts the knots.

*Press a square of the table to get the net with the arms $2,q,r$.* On the yellow squares the game may go on for ever, and on the dark ones too. The light ones are the list.

[[#sum]]One can say it in one line. **A net with three arms belongs to the list exactly if**
$$\frac1p+\frac1q+\frac1r>1 .$$
For three numbers from $3$ on, or for $2$ and two numbers from $4$ on, the sum is at most $1$, and so it is for $2,3$ and a number from $6$ on. For the others it is more than $1$. {sum} A chain fits too, if we allow an arm that has only the middle.

## Along a curve
@ Why does it end for these?

Take only two knots, and note for each how much it has been raised so far. These are two numbers $x$ and $y$, both $0$ at the beginning, and each move makes one of them larger. So the game is a walk in the plane, to the right and upwards.

[[one|One thread]] [[two|Two threads]] [[three|Three threads]]

[[#walk]]*The corners of the walk all lie on one curve.* For the two negative numbers with which the picture begins, and with one thread, it is an ellipse. The corners cannot leave it, and the walk has to end. With two threads between the knots, each of which demands its payment, it is a parabola, and with three it is a hyperbola. Along these one can walk for ever. *Drag the two numbers at the beginning.* (For some beginnings the curve is less than that. With $-1$ and $1$ and two threads it is a pair of parallel lines, and here too the walk goes on for ever.)

The same is true of every net. At the beginning let the number $a_v$ stand at the knot $v$, and let $x_v$ be how much $v$ has been raised, that is, the sum of all $t$ with which it was pressed. Each raising by $t$ adds $2t$ to its number and takes $t$ from its neighbours. So the number at $v$ is now
$$c_v=a_v+2x_v-\sum_{u\text{ beside }v}x_u .$$
Let
$$Q(x)=\sum_{\text{knots}}x_v^2-\sum_{\text{threads}}x_ux_v .$$

*During the whole game $Q(x)+\sum a_vx_v=0$.* At the beginning everything is $0$. And if $v$ is pressed with the number $-t$, only $x_v$ changes, to $x_v+t$. The sum grows by
$$t^2+2tx_v-t\sum_{u\text{ beside }v}x_u+ta_v=t^2+t\,c_v=0 .$$

[[#ends]]Suppose now that $Q(x)>0$ for all $x$ except $0$. On the points at distance $1$ from zero $Q$ has a smallest value $m>0$, so $Q(x)\ge m|x|^2$ everywhere. During the game $m|x|^2\le Q(x)=-\sum a_vx_v\le|a||x|$, and so $|x|\le\frac{|a|}m$. The point $x$ stays in a ball. If the numbers are whole, each move makes a coordinate larger by at least $1$, so there is only room for finitely many moves. **The game ends.** {ends}

And when is $Q$ positive? Take an arm with $p$ knots. Call the values on it $x_1,\dots,x_p$, from the end to the middle, and let $x_p=z$. Then
$$\begin{aligned}&x_1^2+\dots+x_{p-1}^2-x_1x_2-\dots-x_{p-1}x_p\\&\quad=\sum_{i=1}^{p-1}\frac{i+1}{2i}\Bigl(x_i-\frac i{i+1}x_{i+1}\Bigr)^2-\frac{p-1}{2p}z^2 .\end{aligned}$$
(Compare the numbers in front of each $x_i^2$ and each $x_ix_{i+1}$.) Add the three arms, and add $z^2$ for the middle, which was not counted yet. All that is not a square with a positive factor in front is
$$\begin{aligned}&\left(1-\frac{p-1}{2p}-\frac{q-1}{2q}-\frac{r-1}{2r}\right)z^2\\&\quad=\frac12\left(\frac1p+\frac1q+\frac1r-1\right)z^2 .\end{aligned}$$

[[#hinge]]**So $Q$ is positive exactly if $\frac1p+\frac1q+\frac1r>1$.** {hinge} For then a sum of squares is zero only if $z=0$ and, from the middle outwards, all the others are $0$. And if the sum of the fractions is at most $1$, choose $z=1$ and let the value fall evenly along each arm, $x_i=\frac ip$. All the brackets are $0$, and $Q$ is not positive.

The sum of three fractions has now appeared twice, once from excluding nets and once from completing squares. For whole numbers on the list the game always ends, and outside the list it can go on for ever.

## How long
@ How many moves does it take?

[[#dots]]With the net of $E_8$ stands a figure of $240$ dots, $120$ large ones and opposite each of them a small one. Some of the large dots are red. Play, or let it be played. The colours jump about, but *after each move exactly one large dot fewer is red.* When none is left, the game is over.

[[ones|Begin with −1 everywhere]] [[any|Other numbers]] [[play|Play for me]]

We call a list $x$ of whole numbers, one for each knot, a *root* if $Q(x)=1$. The dots are the roots of this net, and the large ones are those whose numbers are not negative. Let the net be on the list, so that $Q$ is positive. As before, the roots lie in a ball, so there are finitely many.

*In a root all numbers are at least $0$, or all are at most $0$.* For write $x=y-z$, where $y$ holds the positive numbers of $x$ and $z$ the negative ones, without their signs. Where $y$ is not $0$, $z$ is, and the threads between the two only add something. So $Q(x)\ge Q(y)+Q(z)$. If both $y$ and $z$ were not $0$, both terms would be whole and positive, and $Q(x)$ would be at least $2$.

*Each knot $v$ exchanges the roots.* Leave all numbers of $x$ as they are and replace $x_v$ by $x'_v=S-x_v$, where $S$ is the sum of its neighbours. In $Q$ the number $x_v$ occurs only in $x_v^2-Sx_v=-x_v\,(S-x_v)$, and this stays the same.

If $x$ is a positive root and not the one with a single $1$ at $v$, then $x'$ is positive too. For $x$ has a positive number at another place, and that has not changed. (A root that has numbers only at $v$ is $1$ or $-1$ there.) So $v$ exchanges the positive roots among themselves, except for the root $e_v$ with a single $1$ at $v$, which becomes $-e_v$. {roots}

[[#count]]Now let the numbers of the game be $c$, and give each root the value $\sum c_vx_v$. Press $v$, where $-t$ stands. The new value of $x$ is the old one plus $2tx_v-tS$. The old value of $x'$ is the old value of $x$ plus $(S-2x_v)\,c_v=t\,(2x_v-S)$. These are the same. *So after the move each root has the value that its partner had.* The positive roots have only exchanged their values, all but $e_v$. Its value was $-t$, and now it is $t$.

So with each move the number of positive roots with a value below zero falls by exactly $1$. When it is $0$, no knot is below zero, for the knots are among the roots. **Every way to play takes equally many moves: as many as there are positive roots whose value is below zero at the beginning.** And here the numbers of the game need not be whole. {moves}

If one begins with $-1$ everywhere, every positive root is below zero. So the game counts them, and one game is enough for each net. For the last three it takes $36$, $63$ and $120$ moves. {counts}

For the two rows without end one can count without playing. In a chain
$$\begin{aligned}2Q(x)&=x_1^2+(x_1-x_2)^2+\dots\\&\quad+(x_{n-1}-x_n)^2+x_n^2 .\end{aligned}$$
If this is $2$, exactly two of the squares are $1$. So a positive root is $1$ on some stretch of the chain and $0$ elsewhere, and there are $\frac{n(n+1)}2$ stretches. For a fork $2,2,r$ with $n=r+2$ knots let $e_1,\dots,e_n$ be the units on $n$ axes at right angles. Write $e_1-e_2$, $e_2-e_3$ and so on to $e_{n-1}-e_n$ on the knots of a chain, and $e_{n-1}+e_n$ on the last knot, which hangs on $e_{n-2}-e_{n-1}$. Each of these arrows has the scalar product $2$ with itself, $-1$ with its neighbours and $0$ with the others. So $2Q(x)$ is the square of the length of the sum of all arrows, each taken $x_v$ times. Such sums are exactly the points with whole coordinates that add up to an even number. For each arrow is such a point. And if the coordinates of a point add up to $2k$, take the last arrow, $e_{n-1}+e_n$, away $k$ times. Then they add up to $0$, and such a point is a sum of the differences, where $e_i-e_{i+1}$ is taken as often as the first $i$ coordinates add up to. For it to be $2$, two coordinates are $1$ or $-1$ and the others $0$. That makes $4\cdot\frac{n(n-1)}2$ roots, and half of them, $n(n-1)$, are positive. {rows}

## The solids
@ What have three fractions to do with the cube?

[[#mirrors]]Three mirrors stand so that they cut a triangle out of a sphere. Its angles are $\frac\pi p$, $\frac\pi q$ and $\frac\pi r$. The mirrors show the triangle again and again, until the sphere is full. *Turn it.*

[[tetra|2, 3, 3]] [[cube|2, 3, 4]] [[icosa|2, 3, 5]] [[prism|2, 2, 6]]

On a sphere the angles of a triangle add up to more than $\pi$. So $\frac1p+\frac1q+\frac1r>1$. That is already our inequality, and it has the same solutions here. If one leaves out the reflections and asks only for rotations, one can prove more.

*Let $N>1$ rotations of the sphere form a group. Then either all turn about one axis, or there are numbers $p,q,r\ge2$ with*
$$\frac1p+\frac1q+\frac1r=1+\frac2N .$$

[[#poles]]*Proof.* Each rotation except the one that does nothing leaves two points of the sphere where they are. We call these the poles. For a pole let $n$ be the number of rotations in the group that leave it alone. The group carries poles to poles, and one with the number $n$ lies in an orbit of $\frac Nn$ poles, which all have the same number. Count the pairs of a rotation that does something and a pole that it leaves alone. By rotations there are $2(N-1)$. By orbits, with the numbers $n_1,n_2,\dots$, there are $\sum\frac N{n_i}(n_i-1)$. Divide by $N$:
$$2-\frac2N=\sum_i\left(1-\frac1{n_i}\right) .$$
The left side is at least $1$ and less than $2$. On the right each term is at least $\frac12$ and less than $1$. So there are two orbits or three. If there are two, $\frac1{n_1}+\frac1{n_2}=\frac2N$. No $n_i$ is larger than $N$, so both are $N$. Then every rotation leaves both poles alone, and there is one axis. If there are three, this is the formula. $\square$

So each finite group of rotations stands beside a net of the list. The rotations about one axis go with the chains. The solutions $2,2,r$ have $N=2r$. For $r\ge3$ the rotations of a flat regular polygon with $r$ corners that may also be turned over have these numbers. For $r=2$ it is the half turns about three axes at right angles, and the rotation that does nothing. The others are $2,3,3$ with $N=12$, for the tetrahedron, $2,3,4$ with $N=24$, for the cube, and $2,3,5$ with $N=60$, for the dodecahedron. {poles} The three numbers say how often the solid comes back to itself in one turn about the middle of an edge, about a corner and about the middle of a face. [The solids themselves](R:dev.geo.motions.solids.three-pentagons) show that these groups exist. {T0: And apart from the position in space there is only one group for each of these solutions.}

## Matrices
@ Is that a coincidence?

[[#kay]]{T0: A rotation of the sphere can be written as a matrix with two rows and two columns of complex numbers, which preserves lengths and has the determinant $1$. It can be done in two ways, $M$ and $-M$. The product of two such matrices belongs to the product of the rotations, and every matrix of this kind belongs to a rotation.} So the matrices that belong to a group of $N$ rotations are a group $G$ of $2N$ matrices. *Press a knot.*

[[gtetra|Tetrahedron]] [[gcube|Cube]] [[gicosa|Dodecahedron]]

$G$ can act on other spaces besides the plane $V=\mathbb C^2$ of these matrices. We ask only for *linear* actions, by matrices. {T0: Every linear action of $G$ on a complex space of finite dimension falls into smallest ones that cannot be split. Up to a change of basis there are only finitely many of these, $W_0,W_1,\dots$ The squares of their dimensions $d_0,d_1,\dots$ add up to the number of elements of $G$.} Draw a knot for each $W_i$. Combine $V$ with $W_i$ into the space $V\otimes W_i$ of dimension $2d_i$: there an element of $G$ acts by its matrix on $V$, in which each of the four numbers is replaced by that number times the matrix on $W_i$. Let this space fall into its parts. {T: $W_j$ occurs among them as often as $W_i$ occurs among the parts of $V\otimes W_j$.} Draw as many threads between $i$ and $j$, each for both directions together. {T: The net hangs together.} No thread goes from a knot to itself. For $-1$ is in $G$ and commutes with everything. So in each action the part on which it acts as $1$ and the part on which it acts as $-1$ are carried to themselves, and in a $W_i$, which cannot be split, only one of the two is there. On $V\otimes W_i$ the two signs are multiplied, so there it acts in the other way.

[[#dims]]Now count dimensions:
$$2d_i=\sum_{j\text{ beside }i}d_j .$$
**The net is balanced, and its weights are the dimensions.** {mckay} (If several threads go from $i$ to $j$, then $d_j$ is counted once for each of them. So it is with the payments in the game.)

*And the balanced nets are only those of the first section*, apart from two knots with two threads. For let $w$ be the weights of a balanced net that hangs together. Two knots with two threads are balanced already, with the weights $1$ and $1$, so they count as a ring of two knots here. The net contains one of those we know. Otherwise it would be on the list, and $Q$ would be positive. But $2Q(w)=\sum w_v\bigl(2w_v-\sum_{u\text{ beside }v}w_u\bigr)=0$. So let $u$ be the weights of the known net inside, and compute $\sum u_v\bigl(2w_v-\sum_{t\text{ beside }v}w_t\bigr)$ over its knots. It is $0$, because $w$ is balanced. Now collect it in another way. The terms $2u_vw_v$ and the threads of the known net make $0$ together, because $u$ is balanced. What is left are the threads at its knots that do not belong to it. Such a thread from $v$ to $t$ takes off $u_vw_t$, and $u_tw_v$ besides if $t$ is a knot of the known net too. All weights are greater than zero, so there are no such threads. As the net hangs together, it is the known one. {balanced}

{T0: And it is always the right one. If the poles have three numbers, take away a knot of weight $1$, and what remains is the net whose arms are these three. If all $N$ rotations turn about one axis, the balanced net is a ring of $2N$ knots, and without one of them it is a chain.} So for the dodecahedron the balanced net is $2,3,6$, with the weights $1,2,3,4,5,6,4,2,3$, and without the knot of weight $1$ it is $2,3,5$. The sum of their squares is $120$, and that is $2\cdot60$. For the cube one gets $48$, and for the tetrahedron $24$. {weights}

John McKay noticed this around 1980. It can be checked group by group. {T0: There is also a reason, in the geometry of the surface that one gets if one glues together the points of $\mathbb C^2$ that $G$ exchanges.}

## Maps
@ Which problems about spaces have a finite answer?

[[#lines]]Three lines through one point of a plane. Whatever they are, as long as they are different, one can choose the two axes and the units so that they become the lines $y=0$, $x=0$ and $y=x$. Now there are four. *Turn the lines, and straighten them.*

[[threelines|Three lines]] [[fourlines|Four lines]] [[straight|Straighten]]

The fourth line cannot be brought to a fixed place. (Where the change needs a reflection, the picture turns the plane over like a sheet of glass.) Its slope $\lambda$ is left over. For a change of coordinates that keeps both axes only stretches along each of them, and if it keeps the diagonal too, it stretches both by the same factor. Then it keeps every line through the point. (The number is a relative of [the cross-ratio of four points](R:dev.geo.infinity.cross-ratio.the-car).) So all pictures with three different lines are the same one. With four different lines, numbered from $1$ to $4$, there is one for each real $\lambda$ except $0$ and $1$, and so infinitely many. {lines}

In general let a net be given, and on each thread an arrow, in either direction. Put a space of finite dimension at each knot and a linear map on each arrow. We call that a *picture*. Two pictures count as the same if one can turn one into the other by changing the bases. For which nets are there, for each choice of the dimensions, only finitely many pictures? Over a field with finitely many elements that is always so. So we ask it of infinite fields, and of the finite ones we ask more: that for each choice of the dimensions one bound holds for all of them together.

[[#gabriel]]Count over a field with $s$ elements. Let $d_v$ be the dimensions, not all of them $0$. The maps can be chosen in $s$ to the power $\sum_{\text{threads}}d_ud_v$ ways. The changes of bases are fewer than $s$ to the power $\sum d_v^2$. And $s-1$ of them, where all the bases are stretched by the same factor, change nothing. So each picture has at most $\frac1{s-1}\,s^{\sum d_v^2}$ forms, and there are at least
$$(s-1)\,s^{-Q(d)}$$
different pictures. {gabriel} *If $Q(d)\le0$, this grows with $s$.* So if the number is to stay bounded for all finite fields, $Q(d)$ must be positive for all dimensions except zero everywhere. Outside the list it is not: take the weights of a balanced net inside as dimensions, and $0$ elsewhere.

{T0: Over a field with infinitely many elements one compares dimensions instead of numbers, and finds infinitely many pictures if $Q(d)\le0$ and not all $d_v$ are $0$.}

**So only for nets of the list can the answer be finite in this sense.** The cross with the dimensions $2;1,1,1,1$ has $Q=4+4-8=0$, and those are the four lines. Over the fields with $s=2,3,5$ elements a machine counted $15$ pictures each time with the dimensions $2;1,1,1$, and $51$, $52$ and $54$ with $2;1,1,1,1$, all arrows pointing to the middle. Among these are also the pictures in which lines fall together or maps are zero. One can count them by hand. An arrow that is not zero gives a line. If at most three different lines occur, only this matters: which arrows are zero, and which of the others give the same line. For $0,1,2,3,4$ arrows that are not zero that makes $1,1,2,5,14$ ways, and with four different lines there are $s-2$ more. So there are $1+3\cdot1+3\cdot2+5=15$ pictures with three arrows, and $1+4\cdot1+6\cdot2+4\cdot5+14+(s-2)=s+49$ with four. {fifteen}

{T0: And on the list the answer is finite. Every picture falls into building blocks, in only one way, and there is exactly one block for each positive root, with the numbers of the root as its dimensions. For $E_8$ there are $120$.} Peter Gabriel proved it in 1972. He had asked about maps, and found the list.

## Two hundred and forty
@ How closely can balls be packed?

[[#gosset]]Take the net $E_8$ once more. The lists $x$ of eight whole numbers are the points of a grid in a space with eight dimensions, if one lets $2Q(x)$ be the square of the length of $x$. This is allowed, for $Q$ is a sum of eight squares with positive factors. No point except zero is nearer to zero than $\sqrt2$, because $Q$ is whole. So there is room for a ball with the diameter $\sqrt2$ round every point, and each ball touches as many others as there are roots, *two hundred and forty*. {balls}

*Drag to turn the figure in its eight dimensions.* What you see is a shadow. Two dots are joined if they are as near to each other as they are to the middle.

[[still|The shadow with thirty corners]] [[turning|Let it turn]]

In the plane a coin touches at most six others, and six coins fit exactly. {coins} {T0: In space a ball touches at most twelve.} (All balls here are equally large, and no two of them overlap.) {T0: In eight dimensions the largest number is $240$, and the $240$ balls round one ball can lie in no other way, apart from rotations and reflections of the whole. And no packing of equal balls in eight dimensions is denser than this one.} Maryna Viazovska proved the last in 2016.

{T0: And the grid can count. For each whole number $n\ge1$ the number of points with $Q(x)=n$ is $240$ times the sum of the cubes of the divisors of $n$.} For $n=2$ that gives $240\cdot(1+8)=2160$.

## One knot too many
@ What happens when the list ends?

[[#over]]The nets $2,3,3$ and $2,3,4$ and $2,3,5$ grow by one knot each time. Go on.

[[r5|2, 3, 5]] [[r6|2, 3, 6]] [[r7|2, 3, 7]]

With $2,3,6$ the sum of the fractions is exactly $1$. The angles of the triangle add up to $\pi$, and that is a triangle in the ordinary plane. The mirrors repeat it without end. This is the net with the balanced weights, on which a game need not end.

With $2,3,7$ the sum is less than $1$, and so the angles are too small for a plane. The triangle lives in the [plane with more than one parallel](/inquiry/hyperbolic), which is drawn here in a disc. The mirror images of our triangle all have the same size there, though towards the rim they are drawn smaller.

[[#area]]On the sphere of radius $1$ the triangle has the area $\pi\left(\frac1p+\frac1q+\frac1r-1\right)$. [Half of every triangle](/treatise/halves) tells where such a rule comes from. For $2,3,5$ this is $\frac\pi{30}$, and the sphere has the area $4\pi$, so there are $120$ triangles. The whole number
$$pqr\left(\frac1p+\frac1q+\frac1r-1\right)=qr+pr+pq-pqr$$
is $3$, $2$, $1$, $0$, $-1$ for $r=3,4,5,6,7$. {area} So $E_8$ is the last before zero.

## One reason
@ Is it always the same reason?

[[#plate]]Here is the whole list. It has two rows without end, and three nets that belong to no row.

For the game and the maps the reason is one and the same: $Q$ is positive. It is also what makes the points $x$ a grid in a space with lengths, and because $Q$ is whole, they keep their distance. (That the packing of $E_8$ is the densest is more than that, and has a proof of its own.) For the solids it is the sum of three fractions, which decides whether $Q$ is positive. The matrices lead back to the balanced nets of the first section. One inequality was met in five ways.

What we took on trust is marked. One thing among it is a riddle more than the rest: why the *same* three numbers appear at the poles of the solid and on the arms of its net. This is what McKay noticed. The picture shows the nets and dimensions as they are known for three groups. That they balance, and that the squares add up to $2N$, one can check there. It does not show that these nets come from the groups, and it is no reason. {T0: The list appears in still more places, among them the simple Lie algebras of finite dimension over the complex numbers in which all roots have the same length, where two that are isomorphic count as one.} Vladimir Arnold asked in 1976 for a common origin of all of them.

::steps
