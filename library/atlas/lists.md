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

So you mend one place and damage the places beside it, and it is not clear that you ever get anywhere. Yet when no number is below zero any more, the game is over. Does it always come to that?

It depends on the net. (Our nets have finitely many knots and hang together. No thread goes from a knot to itself, and between two knots there is at most one, unless we say otherwise.) On some nets the game ends whatever the numbers are and however you play. On others it can go on for ever. The nets of the first kind make a short list: two rows without end, and three nets that belong to no row.

Nobody would remember a list that belonged to a game. But the same one was found by people who had never seen the game, when they asked which solids are regular, how a finite group can act by matrices, which problems about spaces have a finite answer, and how closely balls can be packed. So the question is not only which nets are on it. It is also what these people were all looking at.

## A scale
@ How can one be sure that a game never ends?

A game that ends can be played to its end, and then one knows. That another one never ends cannot be seen by playing, however long one plays. One has to find something that all the pressing does not change.

[[#scale]]So give each knot a weight, the small yellow number. *Twice the weight of a knot shall be the sum of the weights of its neighbours*, and all weights shall be greater than zero. If that can be done, we say that the net *balances*.

[[ring|A ring]] [[cross|A cross]] [[long|A long fork]] [[six|3, 3, 3]] [[seven|2, 4, 4]] [[eight|2, 3, 6]]

Now multiply each number of the game by the weight of its knot, and add. *This sum stays the same in every move.* For if you press a knot of weight $w$ on which $-t$ stands, it gains $2t$, and the sum gains $2tw$. Its neighbours lose $t$ each, so the sum loses $t$ times their weights, and these add up to $2w$.

[[#never]]With this the question is settled for every net that balances. Begin with $-1$ on one knot and $0$ on the others. The sum is below zero and stays there, so there is always a number below zero that can be pressed, and **the game never ends**.

Six kinds of balance can be tried above. On the *ring* every weight is $1$. The *cross* has $2$ in the middle and $1$ at its four ends. The *long fork* grows out of the cross if one draws its middle out into a path, of any length, with the weight $2$ all along it. The other three have three arms, and they are named by the number of knots on each arm, where the middle knot is counted every time: $3,3,3$ and $2,4,4$ and $2,3,6$.

The trouble spreads from these to every larger net. *If a net contains one of them, with more knots or threads besides, the game need not end there either.* For weigh only the knots of the part. When one of them is pressed, the part gains at most what it loses, since there may be more threads than before. When a knot outside is pressed, the part loses or stays as it is. So a sum that is below zero stays below zero. {never}

A net on which every game ends must therefore avoid all six kinds. That is a strong demand, and it leaves very little.

## What is left
@ Which nets contain none of them?

[[#left]]Suppose that a net contains no balanced net of these kinds. It has no ring, so it branches like a tree. No knot has four neighbours, for that would be the cross. And at most one knot has three neighbours, because two of them, with the path between them, would make a long fork.

If there is no such knot at all, the net is a chain. Otherwise three arms leave from one knot, with $p\le q\le r$ knots if the middle is counted each time. They cannot all have three knots or more, because of $3,3,3$, so $p=2$. If $q$ and $r$ were both at least $4$, there would be $2,4,4$, so $q$ is $2$ or $3$. For $q=2$ the third arm may be as long as one likes. For $q=3$ it has at most five knots, because of $2,3,6$.

So this is what remains: the chains, the forks $2,2,r$, and the three nets $2,3,3$ and $2,3,4$ and $2,3,5$. {left} Their usual names are $A_n$, $D_n$, $E_6$, $E_7$ and $E_8$, where the small number counts the knots.

*Press a square of the table to get the net with the arms $2,q,r$.* The light squares are the list. On the yellow ones lie the balanced nets, and on the dark ones those that contain them.

[[#sum]]The light squares fill a strange corner of the table, but one line describes it. **A net with three arms is on the list exactly if**
$$\frac1p+\frac1q+\frac1r>1 .$$
Three numbers from $3$ on give at most $1$. So do $2$ and two numbers from $4$ on, and $2,3$ and a number from $6$ on. All the others give more. {sum} A chain fits too, if one allows an arm that has only the middle.

Up to now the list has only survived. We know that on every other net a game can go on for ever, but not that on these it must end. And why should fractions have anything to do with it, when the game knows only whole numbers?

## Along a curve
@ Why does it end for these?

Both questions have one answer, and with two knots it can be drawn. Note for each knot how much it has been raised so far. These are two numbers $x$ and $y$. Both begin at $0$, and each move makes one of them larger. So a game is a walk in the plane, to the right and upwards.

[[one|One thread]] [[two|Two threads]] [[three|Three threads]]

[[#walk]]*The corners of the walk all lie on one curve.* With one thread, and the two negative numbers with which the picture begins, it is an ellipse. The walk can only go forward, the ellipse gives it no room to do so, and it has to end. If there are two threads between the knots, and each demands its payment, the curve is a parabola. With three it is a hyperbola. Along these one can walk for ever. *Drag the two numbers at the beginning.* (For some beginnings the curve is less than that. With $-1$ and $1$ and two threads it is a pair of parallel lines, and there too the walk goes on for ever.)

What the ellipse does for two knots, a quadratic form does for any number of them. Let $a_v$ be the number that stands at the knot $v$ at the beginning, and let $x_v$ be how much $v$ has been raised since then. Every raising by $t$ adds $2t$ to a number and takes $t$ from its neighbours, so by now the number at $v$ is
$$c_v=a_v+2x_v-\sum_{u\text{ beside }v}x_u .$$
Put
$$Q(x)=\sum_{\text{knots}}x_v^2-\sum_{\text{threads}}x_ux_v .$$

*During the whole game $Q(x)+\sum a_vx_v=0$*, and this is the equation of the curve. At the beginning everything is $0$. If then $v$ is pressed while $-t$ stands there, only $x_v$ changes, to $x_v+t$, and the left side grows by
$$t^2+2tx_v-t\sum_{u\text{ beside }v}x_u+ta_v=t^2+t\,c_v=0 .$$

[[#ends]]If $Q(x)>0$ for all $x$ except $0$, this curve is closed in, like the ellipse. For on the points at distance $1$ from zero $Q$ has a smallest value $m>0$, so $Q(x)\ge m|x|^2$ everywhere. During the game $m|x|^2\le Q(x)=-\sum a_vx_v\le|a||x|$, and hence $|x|\le\frac{|a|}m$. The point $x$ cannot leave a ball. If the numbers are whole, each move makes a coordinate larger by at least $1$, so there is only room for finitely many moves. **The game ends.** {ends}

It remains to see when $Q$ is positive, and this is where the fractions come from. Take an arm with $p$ knots, call the values on it $x_1,\dots,x_p$ from the end to the middle, and let $x_p=z$. One completes the squares, beginning at the end of the arm:
$$\begin{aligned}&x_1^2+\dots+x_{p-1}^2-x_1x_2-\dots-x_{p-1}x_p\\&\quad=\sum_{i=1}^{p-1}\frac{i+1}{2i}\Bigl(x_i-\frac i{i+1}x_{i+1}\Bigr)^2-\frac{p-1}{2p}z^2 .\end{aligned}$$
(Compare the numbers in front of each $x_i^2$ and each $x_ix_{i+1}$.) So each arm is a sum of squares, and it charges the middle for that. Add the three arms, and the $z^2$ of the middle itself, which was not counted yet. Then what stands beside the squares is
$$\begin{aligned}&\left(1-\frac{p-1}{2p}-\frac{q-1}{2q}-\frac{r-1}{2r}\right)z^2\\&\quad=\frac12\left(\frac1p+\frac1q+\frac1r-1\right)z^2 .\end{aligned}$$

[[#hinge]]**So $Q$ is positive exactly if $\frac1p+\frac1q+\frac1r>1$.** {hinge} For then the whole is $0$ only if $z=0$ and, from the middle outwards, all the other values are $0$ too. And if the sum of the fractions is at most $1$, choose $z=1$ and let the values fall evenly along each arm, $x_i=\frac ip$. All the brackets vanish, and $Q$ is not positive.

The two halves now fit. Whoever strikes out the balanced nets and whoever completes squares arrives at the same three fractions, and with whole numbers the game always ends on the list, and only there.

## How long
@ How many moves does it take?

That the game ends does not tell when. One would expect that it depends on how cleverly one plays. Try it on the largest of the three single nets.

[[ones|Begin with −1 everywhere]] [[any|Other numbers]] [[play|Play for me]]

[[#dots]]Whatever you do, a game that begins with $-1$ everywhere takes $120$ moves. The figure beside the net shows why. It has $120$ large dots, and opposite each of them a small one. Some of the large dots are red. The colours jump about as you play, but *after each move exactly one large dot fewer is red*, and when none is left, the game is over.

The dots come from $Q$. Let the net be on the list, so that $Q$ is positive, and call a list $x$ of whole numbers, one for each knot, a *root* if $Q(x)=1$. The dots are the roots, and the large ones are those in which no number is negative. There are only finitely many roots, because they lie in a ball, as the game did.

*In a root all numbers are at least $0$, or all are at most $0$.* For write $x=y-z$, where $y$ holds the positive numbers of $x$ and $z$ the negative ones, without their signs. Where $y$ is not $0$, $z$ is, and the threads between the two parts only add something, so $Q(x)\ge Q(y)+Q(z)$. If neither $y$ nor $z$ were $0$, both terms would be whole and positive, and $Q(x)$ would be at least $2$.

What does pressing a knot $v$ have to do with roots? It makes them change places. Leave all numbers of a root $x$ as they are but the one at $v$, and replace $x_v$ by $x'_v=S-x_v$, where $S$ is the sum of its neighbours. In $Q$ the number $x_v$ occurs only in $x_v^2-Sx_v=-x_v\,(S-x_v)$, which stays the same, so $x'$ is a root again. If $x$ is positive and has a number at some other knot, that number has not changed, so $x'$ is positive too. The only positive root without such a number is $e_v$, with a single $1$ at $v$, and it becomes $-e_v$. So $v$ exchanges the positive roots among themselves, all but this one. {roots}

[[#count]]Now let $c$ be the numbers of the game, and give each root the value $\sum c_vx_v$. When $v$ is pressed, where $-t$ stands, the value of $x$ grows by $2tx_v-tS$. The value that $x'$ had before is the old value of $x$ plus $(S-2x_v)\,c_v=t\,(2x_v-S)$, which is the same. *So after the move each root has the value that its partner had.* The positive roots have only exchanged their values, all but $e_v$. Its value was $-t$, and now it is $t$.

A dot is red if its value is below zero. So each move puts out exactly one red dot, and when there is none left, no knot is below zero either, for each knot $v$ has the value of the root $e_v$. **Every way to play takes equally many moves: as many as there are positive roots whose value is below zero at the beginning.** And for this the numbers of the game need not even be whole. {moves}

If one begins with $-1$ everywhere, every positive root is red. So a single game counts them all, and for the three single nets it takes $36$, $63$ and $120$ moves. {counts}

For the two rows without end one can count without playing, if one finds squares again. In a chain
$$\begin{aligned}2Q(x)&=x_1^2+(x_1-x_2)^2+\dots\\&\quad+(x_{n-1}-x_n)^2+x_n^2 .\end{aligned}$$
If this is $2$, exactly two of the squares are $1$. So a positive root is $1$ on some stretch of the chain and $0$ elsewhere, and there are $\frac{n(n+1)}2$ stretches.

For a fork $2,2,r$ with $n=r+2$ knots, put arrows on the knots. Let $e_1,\dots,e_n$ be units on $n$ axes at right angles. Along a chain write $e_1-e_2$, $e_2-e_3$ and so on to $e_{n-1}-e_n$, and on the last knot, which hangs on $e_{n-2}-e_{n-1}$, write $e_{n-1}+e_n$. Each arrow has the scalar product $2$ with itself, $-1$ with its neighbours and $0$ with the others. So $2Q(x)$ is the square of the length of the sum of all arrows, each taken $x_v$ times. Such sums are exactly the points with whole coordinates that add up to an even number. For each arrow is such a point. Conversely, if the coordinates of a point add up to $2k$, take the last arrow away $k$ times. Then they add up to $0$, and the point is a sum of differences, in which $e_i-e_{i+1}$ is taken as often as the first $i$ coordinates add up to. For the square of the length to be $2$, two coordinates are $1$ or $-1$ and the others $0$. That makes $4\cdot\frac{n(n-1)}2$ roots, and half of them, $n(n-1)$, are positive. {rows}

## The solids
@ What have three fractions to do with the cube?

Everything so far followed from three fractions that add up to more than $1$. Such fractions were known long before anybody pressed knots, for they decide which triangles fit on a sphere.

[[#mirrors]]Three mirrors cut a triangle out of a sphere, with the angles $\frac\pi p$, $\frac\pi q$ and $\frac\pi r$. They show it again and again, until the sphere is full. *Turn it.*

[[tetra|2, 3, 3]] [[cube|2, 3, 4]] [[icosa|2, 3, 5]] [[prism|2, 2, 6]]

On a sphere the angles of a triangle add up to more than $\pi$, and that is our inequality, with the same solutions. The mirrors belong to the solids: the two that meet at the angle $\frac\pi r$ show $r$ triangles of each kind round one point, the middle of a face or a corner. But a solid is not made of mirrors, and one may ask whether the fractions are only an effect of how we drew it. They are not. They come out of the turns alone.

*Let $N>1$ rotations of the sphere form a group. Then either all turn about one axis, or there are numbers $p,q,r\ge2$ with*
$$\frac1p+\frac1q+\frac1r=1+\frac2N .$$

[[#poles]]*Proof.* Each rotation except the one that does nothing leaves two points of the sphere where they are. We call these the poles. For a pole let $n$ be the number of rotations in the group that leave it alone. The group carries poles to poles, and one with the number $n$ lies in [an orbit of $\frac Nn$ poles](R:dev.grp.actions.decomposition-into-orbits.pieces), which all have the same number. Count the pairs of a rotation that does something and a pole that it leaves alone. By rotations there are $2(N-1)$. By orbits, with the numbers $n_1,n_2,\dots$, there are $\sum\frac N{n_i}(n_i-1)$. Divide by $N$:
$$2-\frac2N=\sum_i\left(1-\frac1{n_i}\right) .$$
The left side is at least $1$ and less than $2$. On the right each term is at least $\frac12$ and less than $1$. So there are two orbits or three. If there are two, $\frac1{n_1}+\frac1{n_2}=\frac2N$. No $n_i$ is larger than $N$, so both are $N$. Then every rotation leaves both poles alone, and there is one axis. If there are three, this is the formula. $\square$

So a finite group of rotations that does not keep to one axis carries three numbers of the list with it. For $2,2,r$ the formula gives $N=2r$, for $2,3,3$ it gives $12$, for $2,3,4$ it gives $24$ and for $2,3,5$ it gives $60$. {poles} These are the turns of a flat polygon with $r$ corners that may also be turned over (for $r=2$, the half turns about three axes at right angles), of the tetrahedron, of the cube and of the dodecahedron. For the last three the numbers say how often the solid comes back to itself in one turn about the middle of an edge, about a corner and about the middle of a face. [The solids themselves](R:dev.geo.motions.solids.three-pentagons) show that the groups exist, and apart from its position in space [there is only one for each solution](/atom/grp.linear.finite-subgroups-of-so3).

One would like to put each group beside the net with the same three numbers: the dodecahedron beside $2,3,5$, and the groups with one axis beside the chains. But so far that is only a comparison of numbers. The net has knots and threads, and nothing in the solid seems to correspond to them.

## Matrices
@ Is that a coincidence?

[[#kay]]The knots appear when one lets the group act on something larger than the sphere. Rotations can be written as matrices of real numbers with three rows, but they can also be written with two rows of complex numbers, as [matrices that preserve lengths and have the determinant $1$](/atom/geo.quaternions.rotation). Each rotation can be written so in two ways, $M$ and $-M$, and products go with products. So a group of $N$ rotations becomes a group $G$ of $2N$ matrices, which acts on the plane $V=\mathbb C^2$.

[[gtetra|Tetrahedron]] [[gcube|Cube]] [[gicosa|Dodecahedron]]

$V$ is not the only space on which $G$ acts by matrices. [Every such action on a complex space of finite dimension falls into smallest ones](/atom/grp.extensions.complete-reducibility) that cannot be split, and up to a change of basis there are only finitely many of these, $W_0,W_1,\dots$ [The squares of their dimensions $d_0,d_1,\dots$ add up to the number of elements of $G$.](/atom/grp.extensions.permutation-character) These smallest actions are the knots. *Press one of them.*

The threads are drawn by $V$. Combine $V$ with $W_i$ into the space $V\otimes W_i$ of dimension $2d_i$. There an element of $G$ acts by its matrix on $V$, in which each of the four numbers is replaced by that number times the matrix on $W_i$. Let this space fall into its parts, and draw as many threads from $W_i$ to $W_j$ as $W_j$ occurs among them. It does not matter from which end one looks, for [$W_i$ occurs as often in $V\otimes W_j$](/atom/grp.root-systems.mckay) {both}, and the net hangs together {hang}. Nor does a thread go from a knot to itself. For $-1$ is in $G$ and commutes with everything. So in each action the part on which it acts as $1$ and the part on which it acts as $-1$ are carried to themselves, and in a $W_i$, which cannot be split, only one of the two is there. On $V\otimes W_i$ it acts with the other sign.

[[#dims]]Now one only has to count dimensions:
$$2d_i=\sum_{j\text{ beside }i}d_j .$$
**The net balances, and its weights are the dimensions.** {mckay} (If several threads go from $i$ to $j$, then $d_j$ is counted once for each of them, like the payments in the game.)

We have met such nets, at the very beginning, as the ones on which a game never ends. *And there are no others*, apart from two knots with two threads. For let $w$ be the weights of a balanced net that hangs together. Two knots with two threads balance already, with the weights $1$ and $1$, so we count them as a ring of two. If the net contained none of those we know, it would be on the list, and $Q$ would be positive. But $2Q(w)=\sum w_v\bigl(2w_v-\sum_{u\text{ beside }v}w_u\bigr)=0$. So it contains a known one. Let $u$ be the weights of that, and compute $\sum u_v\bigl(2w_v-\sum_{t\text{ beside }v}w_t\bigr)$ over its knots. This is $0$, because $w$ balances. Now collect it in another way. The terms $2u_vw_v$ and the threads of the known net make $0$ together, because $u$ balances. What is left are the threads at its knots that do not belong to it. Such a thread from $v$ to $t$ takes off $u_vw_t$, and $u_tw_v$ besides if $t$ is a knot of the known net too. All weights are greater than zero, so there are no such threads, and since the net hangs together, it is the known one. {balanced}

[[#which]]Which one belongs to which solid? Count the knots of weight $1$. They are the actions of $G$ on a line, so each of them gives every matrix of $G$ a number, and products go to products. The balanced nets with three arms have $3$, $2$ and $1$ such knots, the cross and the long forks have $4$, and on a ring all are of this kind.

The turns of the tetrahedron, the cube and the dodecahedron contain two half turns about axes at right angles. Their matrices satisfy $AB=-BA$. Numbers do not care about the order, so $-1$ gets the number $1$, and $M$ and $-M$ get the same. We are looking for ways to give numbers to the rotations themselves. [Seen as permutations](/atom/grp.linear.rotation-groups-of-the-solids), these are the $12$ even ones of the four corners of the tetrahedron, all $24$ of the four diagonals of the cube, and the $60$ even ones of the five cubes that fit into a dodecahedron. In the tetrahedron there are three half turns. The other turns carry them into each other, so they get the same number, and each is the product of the other two, so this number is its own square. It is $1$. What remains free is one turn by a third, which can get any of the three cube roots of $1$. In the cube all exchanges of two diagonals get the same number, $1$ or $-1$, and everything is made of them, which leaves two ways. And the group of the dodecahedron [cannot be taken apart](R:dev.grp.sylow.order-sixty.only-one-simple-group), so all its turns get $1$.

So the tetrahedron has the net $3,3,3$, the cube $2,4,4$ and the dodecahedron $2,3,6$. {ones} The squares of the weights confirm it: they add up to $24$, $48$ and $120$, which is $2N$ each time. {weights} Take away a knot of weight $1$, and **what remains is $2,3,3$ and $2,3,4$ and $2,3,5$, the net with the three numbers of the solid.** The other groups join in. For $2,2,r$ the matrices are generated by $C$, for the turn by $\frac{2\pi}r$, and $B$, for a half turn that turns it over, with $BCB^{-1}=C^{-1}$ and $B^2=C^r=-1$. So the number of $C$ is $1$ or $-1$, and for each of these there are two square roots for $B$, which makes four ways. The squares add up to $4r$, so the fork has $r-1$ knots of weight $2$, and without one of its ends it is $2,2,r$. And if all rotations turn about one axis, all matrices commute, every smallest action is on a line, and the net is a ring of $2N$ knots. Without one of them it is a chain. {forks}

John McKay noticed all this around 1980. We have found the three numbers twice, once at the poles and once on the arms, and checked group by group that they agree. {T0: For the groups with three kinds of poles there is one reason. Glue together the points of $\mathbb C^2$ that $G$ exchanges. The surface that one gets has one bad point. It can be repaired by a line in its place, the sphere of the directions divided by the rotations, on which hang three chains of $p-1$, $q-1$ and $r-1$ further lines, one chain for each kind of pole. With one more knot these lines are joined as in McKay's net, and with the same weights.}

## Maps
@ Which problems about spaces have a finite answer?

In McKay's nets a space sits at each knot, and the weights are the dimensions. That invites one to forget the group and to ask what one can do with a net of spaces if the threads are maps between them. The cross, with the weights $2;1,1,1,1$, is the first case: a plane, and four lines in it.

[[#lines]]Begin with three lines through one point of the plane. Whatever they are, as long as they are different, one can choose the two axes and the units so that they become the lines $y=0$, $x=0$ and $y=x$. *Turn the lines, and straighten them.*

[[threelines|Three lines]] [[fourlines|Four lines]] [[straight|Straighten]]

With four lines this fails. The first three can still be straightened, but then the fourth cannot be brought to a fixed place. (Where the change needs a reflection, the picture turns the plane over like a sheet of glass.) For a change of coordinates that keeps both axes only stretches along each of them, and if it keeps the diagonal too, it stretches both by the same factor. Then it keeps every line through the point, and the slope $\lambda$ of the fourth line is left over. (It is a relative of [the cross-ratio of four points](R:dev.geo.infinity.cross-ratio.the-car).) So all pictures of three different lines are the same one, but with four different lines, numbered from $1$ to $4$, there is one for each real $\lambda$ except $0$ and $1$. {lines}

So the plane with three lines is a problem with a finite answer, and the plane with four lines is not. Which nets are of the first kind? Give each thread an arrow, in either direction. Put a space of finite dimension at each knot and a linear map on each arrow, and call that a *picture*. Two pictures count as the same if one can turn one into the other by changing the bases. We ask for the nets that have, for each choice of the dimensions, only finitely many pictures.

[[#gabriel]]One can count the freedom on both sides. Let $d_v$ be the dimensions, not all of them $0$. The maps are made of $\sum_{\text{threads}}d_ud_v$ numbers, and the changes of bases of $\sum d_v^2$. The difference of the two is $-Q(d)$. *So if $Q(d)\le0$, there are at least as many numbers to be brought in order as there are numbers to do it with*, and one of those is wasted, for if all bases are stretched by the same factor, nothing changes.

Over an infinite field this shows that there are infinitely many pictures. For suppose that finitely many were enough, and let $m\ge n$ be the two numbers. Then every choice of the $m$ numbers of the maps would come from one of finitely many by a change of bases. In a change of bases some entry is not $0$, and by a common factor it can be made $1$. So all choices lie in finitely many families, in each of which the $m$ numbers are quotients of polynomials in only $n-1$ variables. Then [the $m$ numbers satisfy an equation](/atom/fld.transcendental.degree): there is a polynomial in $m$ variables, not zero, that vanishes on the whole family. The product of these polynomials, one for each family, vanishes at every choice. Over an infinite field only the polynomial zero does that. {infinite}

Over a field with finitely many elements the number of pictures is always finite, but the same excess makes it grow with the field. If there are $s$ elements, the maps can be chosen in $s$ to the power $\sum d_ud_v$ ways, and there are fewer than $s$ to the power $\sum d_v^2$ changes of bases, of which $s-1$ change nothing. So there are at least
$$(s-1)\,s^{-Q(d)}$$
different pictures. {gabriel}

**So the answer can be finite only if $Q(d)$ is positive for all dimensions, and that means, only for the nets of the list.** For every other net contains one that balances. Take its weights as dimensions, and $0$ elsewhere, and $Q(d)=0$. With the cross these are the four lines, and one can watch the count grow. Let all arrows point to the plane. An arrow that is not zero gives a line. If at most three different lines occur, it only matters which arrows are zero, and which of the others give the same line. For $0,1,2,3,4$ arrows that are not zero that makes $1,1,2,5,14$ ways, and with four different lines there are $s-2$ more. So with three arrows there are $1+3\cdot1+3\cdot2+5=15$ pictures over every finite field, and with four there are $1+4\cdot1+6\cdot2+4\cdot5+14+(s-2)=s+49$. {fifteen}

On the list the answer is finite, and it is one that we have seen. Every picture [falls into building blocks, in only one way](/atom/ring.quivers.krull-schmidt), and [there is exactly one block for each positive root](/atom/ring.quivers.gabriel), with the numbers of the root as its dimensions. Peter Gabriel proved it in 1972. So the $120$ moves of the longest game and the $120$ blocks for $E_8$ are counted by the same dots.

## Two hundred and forty
@ How closely can balls be packed?

[[#gosset]]What kind of figure do these dots make? For the net $E_8$ the form $Q$ is a sum of eight squares with positive factors, so one may let $2Q(x)$ be the square of the length of $x$. Then the lists $x$ of eight whole numbers are the points of a grid in a space with eight dimensions, and the roots are its points at distance $\sqrt2$ from zero. No point except zero is nearer, because $Q$ is whole. So there is room for a ball with the diameter $\sqrt2$ round every point, and each ball touches as many others as there are roots, *two hundred and forty*. {balls}

*Drag to turn the figure in its eight dimensions.* What you see is a shadow. Two dots are joined if they are as near to each other as they are to the middle.

[[still|The shadow with thirty corners]] [[turning|Let it turn]]

Is that many? In the plane a coin touches at most six others, and six fit exactly. {coins} {T0: In space a ball touches at most twelve}, and those can still be pushed about. (All balls here are equally large, and no two of them overlap.) In eight dimensions [the largest number is $240$](/atom/geo.packing.delsarte), {T0: and the $240$ balls can lie in no other way, apart from rotations and reflections of the whole.}

[[#one]]The grid owes this to one more number. The squares under "Along a curve" also give the volume of its cells. Twice the sum of squares has the factors $\frac{i+1}i$ along each arm, whose product is $p$, and $\frac1p+\frac1q+\frac1r-1$ at the end, and so the square of the volume is
$$pqr\left(\frac1p+\frac1q+\frac1r-1\right)=qr+pr+pq-pqr .$$
For $2,3,5$ that is $15+10+6-30=1$. {cell} So there is exactly one point for each unit of volume, though no two points are nearer than $\sqrt2$. The scalar products are whole besides, and the squares of the lengths are even, and that is enough to fix how many points lie at each distance. [For each whole number $n\ge1$ the number of its points with $Q(x)=n$ is $240$ times the sum of the cubes of the divisors of $n$](/atom/nt.modforms.e8), for example $240\cdot(1+8)=2160$ for $n=2$. {T0: And no packing of equal balls in eight dimensions is denser than this one.} That was proved by Maryna Viazovska in 2016.

## One knot too many
@ What happens when the list ends?

[[#over]]This whole number, $qr+pr+pq-pqr$, has been counting down all the time. It is $3$ for $2,3,3$ and $2$ for $2,3,4$, as many as there were knots of weight $1$, and $1$ for $2,3,5$. Let the arm grow by one more knot, and by another.

[[r5|2, 3, 5]] [[r6|2, 3, 6]] [[r7|2, 3, 7]]

At $2,3,6$ it is $0$. The fractions add up to exactly $1$, the net balances, and a game need not end. The three mirrors now stand on a triangle whose angles add up to $\pi$, and that is a triangle in the ordinary plane, which they repeat without end.

At $2,3,7$ it is $-1$, and the angles are too small for the plane as well. The triangle lives in the [plane with more than one parallel](/inquiry/hyperbolic), which is drawn here in a disc. The mirror images all have the same size there, though towards the rim they are drawn smaller.

[[#area]]On the sphere one can measure what is being used up. If its radius is $1$, the triangle has the area $\pi\left(\frac1p+\frac1q+\frac1r-1\right)$, because [half of every triangle](/treatise/halves) can be taken away from a surface without a loss. In the row $2,3,3$ and $2,3,4$ and $2,3,5$ it shrinks from $\frac\pi6$ to $\frac\pi{12}$ and to $\frac\pi{30}$. The sphere has the area $4\pi$, so of the last one it takes $120$ to cover it. {area} The next would have the area zero, and no sphere is made of such triangles.

## One reason
@ Is it always the same reason?

[[#plate]]Here is the whole list. For the game and for the maps the reason was the same one, word for word: $Q$ is positive. There it kept a walk from running away, and here it kept enough changes of bases at hand for all the maps. In the packing the same $Q$ was a length. In the solids the three fractions came first, from counting poles, and they are what is left of $Q$ when all squares are completed. The matrices brought back the balanced nets, on which $Q$ comes down to zero but not below.

So one inequality was met in five ways. That the numbers at the poles of a solid are the arms of its net was checked group by group, and it is the place where the coincidence is most surprising. The list goes on from here. It appears [among the simple Lie algebras](/atom/ring.lie-structure.serre) of finite dimension over the complex numbers: those in which all roots have the same length correspond to [the nets of the list](/atom/grp.root-systems.classification), one to each. Vladimir Arnold asked in 1976 for a common origin of all of them.

::steps
