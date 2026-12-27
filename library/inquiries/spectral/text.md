title: Quiet directions
question: What is hidden in a symmetrical table?
design: spectral
needs: lists of numbers and their length, products of tables, sine and cosine, a continuous function on a closed bounded set has a largest value; some physics in the third chapter
colour: #5d3a1a
form: chapters

# A cloud of points
@ In which direction does a cloud point?

Here are some points in the plane. Their centre is at the middle of the picture. A line goes through the centre, and you can turn it.

:::piece cloud
:::

*Turn the line, and pull the points if you like.* From each point a perpendicular falls on the line. The first bar is the sum of the squares of the distances *along* the line, from the centre to the feet. The second is the sum of the squares of the distances of the points *from* the line.

:::try turnit
In which position is the first bar longest, and in which is it shortest? How do the two positions lie to each other, for any cloud?
+++ A hint
What happens to the sum of the two bars when you turn the line?
+++ Ours
The two positions are perpendicular to each other. For each point $p$ the square of its distance from the centre is the sum of the squares of the two distances, by Pythagoras. So the two bars together always have the same length. The second bar for one line is the first bar for the perpendicular line. So the first bar is longest for a line exactly when it is shortest for the perpendicular one.
:::

So a cloud in the plane has a direction in which it is longest, and perpendicular to it the one in which it is shortest. (If all directions are equally long, take any two.) The line of the longest direction is also the one that passes nearest to all the points, if one measures by the squares of the distances. Whoever puts a line through measured points in this way finds the longest direction of a cloud.

Now take a cloud in space, a swarm of bees or a potato made of many small pieces. Again there is a longest direction and a shortest one. Are they perpendicular?

:::try space
Why does the reason that we had in the plane not work in space?
+++ Ours
In space, Pythagoras speaks of *three* perpendicular directions. The spreads along three such directions have a constant sum. If the first is the longest, the other two together have the least sum. That does not say that the shortest direction is among those perpendicular to the first. It could be that a direction that is perpendicular to neither is still shorter.
:::

And yet they always are perpendicular. More than that: in every cloud one finds three directions, perpendicular to each other, in which the cloud is quiet in a sense that we have still to find. Nobody has arranged the points for this. Where does the right angle come from?

## Six numbers

Let us write a point as a list $p = (p_1, p_2, p_3)$, and a direction as a list $u$ of length $1$. For two lists let $x \cdot y$ be the sum of the products of their entries. The foot of the perpendicular from $p$ has the distance $p \cdot u$ from the centre, with a sign. So the spread of the cloud along $u$ is the sum of all $(p \cdot u)^2$.

:::try sixnumbers
Show that the spread along $u$ is $\sum_{i,j} a_{ij}u_iu_j$, with a table $a_{ij}$ that does not depend on $u$. How many numbers must one store of a cloud of a million points, to know its spread in every direction?
+++ Ours
$(p \cdot u)^2 = \bigl(\sum_i p_iu_i\bigr)\bigl(\sum_j p_ju_j\bigr) = \sum_{i,j}p_ip_j\,u_iu_j$. Add this over all points. So $a_{ij}$ is the sum of $p_ip_j$ over all points $p$. The table has three rows and three columns, and $a_{ij} = a_{ji}$. So there are only *six* different numbers, three on the diagonal and three beside it.
:::

A table with $a_{ij} = a_{ji}$ is called *symmetrical*. Let $Au$ be the list with the entries $\sum_j a_{ij}u_j$. Then the spread is $u \cdot Au$. The million points have gone. All that the spreads know of the cloud is in a small symmetrical table, and in it the three directions must be hidden.

:::answer 0
A first answer, however rough. **What is hidden in a symmetrical table?** What do you expect of a table with a hundred rows?
:::

# Turn it away
@ Can the table be made quiet?

If one looks at the same cloud from other directions, the table changes. Let $q_1, \dots, q_n$ be new directions, all of length $1$ and perpendicular to each other. In them the table has the entries
$$b_{ij} = q_i \cdot Aq_j .$$
It is symmetrical again. For in $x \cdot Ay = \sum a_{ij}x_iy_j$ one may exchange $x$ and $y$, because $a_{ij} = a_{ji}$. We will use this sentence all the time: *$x \cdot Ay = y \cdot Ax$.*

What would be the best view? One in which only the diagonal is left. Then $u \cdot Au = b_{11}u_1^2 + b_{22}u_2^2 + \dots$ in the new coordinates, and nothing is mixed any more. Can it always be reached?

:::piece jacobi
:::

*Press a number beside the diagonal.* The two directions that belong to it are turned, in their plane, until this number is $0$. All other directions stay where they are. But the numbers in the same rows and columns change too, and a $0$ that you had already may be spoilt.

:::try chase
Is it hopeless? Go on pressing, always the largest number beside the diagonal, and watch the sum of the squares of all numbers beside it.
+++ Ours
A zero does get lost again, but what comes back is smaller. After about a dozen presses hardly anything is left. The sum of the squares never goes up.
:::

There are three things to understand. That a turn to $0$ always exists, that the sum falls, and that all this leads to the end.

## A quarter turn

:::try quarter
Let $q_1$ and $q_2$ be two perpendicular directions with $b = q_1 \cdot Aq_2 \neq 0$. Show without a formula for the angle that one can turn the two in their plane, by less than a quarter turn, so that this number becomes $0$.
+++ A hint
What is the number after a whole quarter turn?
+++ Ours
After a quarter turn $q_1$ has become $q_2$, and $q_2$ has become $-q_1$. So the number is $q_2 \cdot A(-q_1) = -b$. While one turns, it changes continuously from $b$ to $-b$. So somewhere on the way it was $0$.
:::

## What a turn cannot change

:::try trace
Let $q_1, \dots, q_n$ be perpendicular directions of length $1$ in the space of lists of $n$ numbers. Show that the sum of the diagonal, $\sum_i q_i \cdot Aq_i$, is always the same, namely $a_{11} + \dots + a_{nn}$. Then show that the sum of the squares of *all* entries $b_{ij}$ is always the same.
+++ A hint
Every list $x$ is the sum of its parts $(q_i \cdot x)\,q_i$. So $x \cdot y = \sum_i (q_i \cdot x)(q_i \cdot y)$. Use this for lists with a single $1$.
+++ Another hint
For the second part look at the table $A^2$, which one gets by using $A$ twice. What is its diagonal in the new directions?
+++ Ours
There are $n$ perpendicular directions, so every list is the sum of its parts. Let $e_j$ be the list with a single $1$ in the place $j$. The number $q_i \cdot e_j$ is the entry $j$ of $q_i$. So $\sum_i q_i(j)\,q_i(k) = e_j \cdot e_k$, which is $1$ for $j = k$ and otherwise $0$. So
$$\sum_i q_i \cdot Aq_i = \sum_{j,k}a_{jk}\sum_i q_i(j)\,q_i(k) = \sum_j a_{jj} .$$
For the squares: $\sum_i (q_i \cdot Aq_j)^2$ is the square of the length of $Aq_j$, that is $Aq_j \cdot Aq_j = q_j \cdot A(Aq_j)$. Add up over $j$. This is the sum of the diagonal of the symmetrical table $A^2$, and that is always the same by the first part.
:::

:::try falls
Turn two directions so that the number $b$ between them becomes $0$. Show that the sum of the squares of all entries beside the diagonal falls by exactly $2b^2$.
+++ A hint
The four entries that belong to the two directions are a symmetrical table with two rows. Use what was just shown for this small table and for the large one.
+++ Ours
Call the two directions $1$ and $2$. For the small table with $b_{11}, b_{12}, b_{21}, b_{22}$ the sum of the squares does not change. Before, it is $b_{11}^2 + b_{22}^2 + 2b^2$, and afterwards it is the squares of the two new diagonal entries alone. So the squares on the diagonal have grown by $2b^2$. The other diagonal entries belong to directions that have not moved. And in the large table the sum of all squares has not changed. So the sum beside the diagonal has fallen by $2b^2$.
:::

Now it is easy to come to the end. If there are $N = \frac{n(n-1)}2$ places above the diagonal, the largest number $b$ beside it has $b^2 \geq \frac{S}{2N}$, where $S$ is the sum of the squares. So one press takes away at least the part $\frac1N$ of $S$, and after a few times $N$ presses almost nothing is left. Carl Jacobi proposed this way of calculating in 1846, long before there were computers to do it.

:::try arrive
"Almost nothing" is not nothing. Show that there are perpendicular directions in which *every* number beside the diagonal is exactly $0$.
+++ A hint
Among all lists of $n$ perpendicular directions of length $1$ look for the one in which $S$ is least.
+++ Ours
A choice of directions is a list of $n^2$ numbers between $-1$ and $1$ which satisfies some equations. So all choices together form a closed and bounded set, and $S$ is a continuous function on it. So it has a least value somewhere. If this were not $0$, some number beside the diagonal would not be $0$, and by one more turn $S$ would become smaller. That cannot be.
:::

:::law The axes of a symmetrical table
For every symmetrical table $A$ of real numbers with $n$ rows there are $n$ directions $q_1, \dots, q_n$ of length $1$, perpendicular to each other, and real numbers $\lambda_1, \dots, \lambda_n$ with $Aq_i = \lambda_iq_i$.
:::

For if only the diagonal is left, $Aq_i$ has the product $0$ with every $q_j$ except $q_i$, so it is a multiple of $q_i$. We call the $q_i$ *axes* of the table and the $\lambda_i$ its *numbers*. Everywhere else one calls them eigenvectors and eigenvalues. These are the quiet directions. The table does not mix them, it only stretches each of them by its number.

:::try perpendicular
Let $Ax = \lambda x$ and $Ay = \mu y$, with $\lambda \neq \mu$. Show that $x$ and $y$ are perpendicular, without knowing how they were found.
+++ Ours
$\mu\,(x \cdot y) = x \cdot Ay = y \cdot Ax = \lambda\,(x \cdot y)$. As $\lambda \neq \mu$, we have $x \cdot y = 0$.
:::

So the right angle is not in the cloud. It is in the symmetry $a_{ij} = a_{ji}$. A list $x = x_1q_1 + \dots + x_nq_n$ of length $1$ has $x \cdot Ax = \lambda_1x_1^2 + \dots + \lambda_nx_n^2$, an average of the numbers. So the longest direction of a cloud belongs to the largest number, and the shortest to the smallest, and if these are different, they are perpendicular.

Can two tables be made quiet at the same time, by one turn for both? Usually not. Of two clouds each has its own axes. But there is a simple sign that tells when it is possible, and one does not have to know any axis for it.

:::try shared
Let $A$ and $B$ be symmetrical tables with $n$ rows. Show that there are $n$ perpendicular directions that are axes of both, exactly if it makes no difference which of the two is used first, $AB = BA$.
+++ A hint
For one direction look at both tables in the common axes. For the other let $V$ consist of all lists $x$ with $Ax = \lambda x$, for one number $\lambda$ of $A$. What does $B$ do with them?
+++ Ours
In common axes $q_i$ both tables only stretch, so $ABq_i = \lambda_i\mu_iq_i = BAq_i$, and as every list is a mixture of the $q_i$, $AB = BA$.

Conversely let $AB = BA$. If $Ax = \lambda x$, then $A(Bx) = B(Ax) = \lambda Bx$. So $B$ sends $V$ into itself. Choose perpendicular directions of length $1$ in $V$. In them $B$ has, on $V$, a symmetrical table, and by the law it has axes that lie in $V$. All directions in $V$ are axes of $A$, so these are axes of both. Do this for each number $\lambda$ of $A$. The spaces $V$ for different numbers are perpendicular to each other, and together they contain all axes of $A$. So one gets $n$ common axes.
:::

:::read R:dev.lin.spectral.symmetric.tilted-ellipse | Why has a real symmetric matrix an orthonormal basis of eigenvectors?
Another way to the same law, over the highest point of $x \cdot Ax$, with a tilted ellipse as the beginning.
:::

# The thrown book
@ What do the axes do when nobody has drawn them?

Take a book that you do not mind dropping, with a rubber band round it. Throw it into the air so that it spins. If it spins about the axis through its covers, it goes on calmly. If it spins about the axis along its back, it is calm as well. Now the third way: hold it like a tray, with the back to the left, and throw it so that it turns over towards you. It turns, and on the way it also twists, and when you catch it, the back is on the right.

Why just this axis? And what are the axes of a potato?

:::try heavy
How hard it is to spin a body about a line through its centre depends on the sum $J$ of all $m \cdot r^2$, over its small pieces, where $m$ is the mass of a piece and $r$ its distance from the line. Show that for each body there are three perpendicular axes $q_1, q_2, q_3$ and three numbers with $J = J_1u_1^2 + J_2u_2^2 + J_3u_3^2$, where $u_1, u_2, u_3$ are the parts of the direction $u$ of the line along the axes.
+++ A hint
Compare with the spread along $u$.
+++ Ours
By Pythagoras $r^2 = |p|^2 - (p \cdot u)^2$ for a piece at the place $p$. So $J$ is $\sum m|p|^2$ minus the spread along $u$, where each point counts with its mass. The spread is $u \cdot Au$ with a symmetrical table. In its axes it is $\lambda_1u_1^2 + \lambda_2u_2^2 + \lambda_3u_3^2$. As $u_1^2 + u_2^2 + u_3^2 = 1$, we get the formula, with $J_i = \sum m|p|^2 - \lambda_i$.
:::

So for its spinning a potato is no more complicated than a brick. Six numbers say everything, three for the directions of the axes and three for the $J_i$. Let us now number them so that $J_1 < J_2 < J_3$.

While the body flies, physics says that two things do not change: the size of its spin, and its energy. We describe the spin by the arrow $L$ of the angular momentum, *as one sees it from the body*, with the parts $L_1, L_2, L_3$ along the three axes. Let the length be $1$. Then
$$L_1^2 + L_2^2 + L_3^2 = 1, \qquad \frac{L_1^2}{J_1} + \frac{L_2^2}{J_2} + \frac{L_3^2}{J_3} = E .$$
The first says that the tip of $L$ stays on a ball. The second is again a symmetrical table in its axes.

:::piece ball
:::

*The ball is fixed in the book. The point is the direction of the spin, seen from the book.* Pull it, and you see the whole way on which it travels during the flight. Begin close to one of the three axes.

:::try middle
Show that the way stays close to the first axis if it begins close to it, and the same for the third. What is different at the middle one?
+++ A hint
Use the first equation to get rid of $L_1^2$ in the second. What signs do the other two terms have?
+++ Ours
Put $c_i = \frac1{J_i}$, so $c_1 > c_2 > c_3$. With $L_1^2 = 1 - L_2^2 - L_3^2$ the second equation says
$$(c_1 - c_2)\,L_2^2 + (c_1 - c_3)\,L_3^2 = c_1 - E .$$
The right side does not change during the flight, and both factors on the left are positive. If $L_2$ and $L_3$ are small at the beginning, the right side is small, and so $L_2$ and $L_3$ stay small for ever. The same calculation at the third axis gives two factors $c_1 - c_3$ and $c_2 - c_3$, which are positive too.

At the middle axis one gets
$$(c_1 - c_2)\,L_1^2 - (c_2 - c_3)\,L_3^2 = E - c_2 .$$
Now one factor is positive and the other negative. $L_1$ and $L_3$ may both grow, and the equation still holds. Nothing holds the spin back.
:::

And it does not stay. If it begins near the middle axis with $E > c_2$, then $L_1$ is never $0$ by the last equation. So the way is a closed curve round the first axis. (With $E < c_2$ it goes round the third axis in the same manner, and $E = c_2$ is the exception between the two.) Together with a point $(L_1, L_2, L_3)$ it contains the point $(L_1, -L_2, L_3)$. The spin can come to rest only on an axis, so it runs through the whole curve, and at some time it is on the opposite side. Seen from the room it is the spin that keeps its direction. So it is the *book* that has turned over.

A coin has $J_1 = J_2$, and for it there is no middle axis. A ball has none at all. But a body with three different numbers has one, whatever its shape, and nobody can see it from outside.

# Walks and friends
@ What does a net know about its numbers?

Symmetrical tables come from quite another side too. Let there be a net: some points, and lines between some pairs of them. Write $a_{ij} = 1$ if the points $i$ and $j$ are joined, and otherwise $0$. If $i$ is joined to $j$, then $j$ is joined to $i$. So the table is symmetrical, and the net has axes and numbers. What for?

:::try walks
A walk goes from point to point along lines, and it may go back and forth. Show that the entry $(i, j)$ of $A^k$ is the number of walks with $k$ steps from $i$ to $j$. Conclude that $\lambda_1^k + \dots + \lambda_n^k$ is the number of all walks with $k$ steps that end where they began.
+++ A hint
For the second part, remember what a turn of the axes cannot change.
+++ Ours
For $k = 1$ this is the definition. A walk with $k + 1$ steps from $i$ to $j$ consists of a walk with $k$ steps from $i$ to some $m$ and a line from $m$ to $j$. So their number is the sum over $m$ of (entry $(i, m)$ of $A^k$) times $a_{mj}$, and that is the entry $(i, j)$ of $A^{k+1}$.

The walks that end where they began are counted by the sum of the diagonal of $A^k$. This sum is the same in the axes. There $A^k$ has the numbers $\lambda_i^k$ on the diagonal, since $A^kq_i = \lambda_i^kq_i$.
:::

For $k = 1$ the sum is $0$, for $k = 2$ it is twice the number of lines, and for $k = 3$ six times the number of triangles. So the numbers $\lambda_i$ of a net, which are roots and cosines and rarely whole, always conspire to give whole numbers.

:::try golden
Find the axes and the numbers of the path with four points, $1 - 2 - 3 - 4$.
+++ A hint
Write a number at each point. The rule for an axis is: $\lambda$ times the number at a point is the sum of the numbers at its neighbours. Try numbers that are the same from left and from right, and then numbers that change the sign.
+++ Ours
Take $1, t, t, 1$. At the first point the rule says $\lambda = t$, at the second $\lambda t = 1 + t$. So $t^2 = t + 1$, and $t = \frac{1 \pm \sqrt5}2$. Take $1, t, -t, -1$. Now $\lambda = t$ and $\lambda t = 1 - t$, so $t^2 = 1 - t$ and $t = \frac{-1 \pm \sqrt5}2$. These are four numbers, $\varphi, \frac1\varphi, -\frac1\varphi, -\varphi$ with the golden ratio $\varphi = 1.618\dots$ They are different, so the four axes are perpendicular, and there are no others.

Check: the sum is $0$. The sum of the squares is $2\varphi^2 + \frac2{\varphi^2} = 6$, twice the three lines.
:::

:::try grow
Show that the largest number $\lambda_1$ of a net lies between the average number of neighbours of a point and the largest one. How many walks with $k$ steps are there at most, if a net has $n$ points?
+++ A hint
For the lower bound try the list $\mathbf 1$ that consists of ones only. For the upper bound look at the largest entry of an axis.
+++ Another hint
The number of all walks with $k$ steps is the sum of all entries of $A^k$, that is $\mathbf 1 \cdot A^k\mathbf 1$. Why is no $|\lambda_i|$ larger than $\lambda_1$?
+++ Ours
$\mathbf 1 \cdot A\mathbf 1$ is the sum of all entries, so the sum of the numbers of neighbours, and $|\mathbf 1|^2 = n$. As $x \cdot Ax \leq \lambda_1|x|^2$ for every $x$, the average is at most $\lambda_1$. Now let $Ax = \lambda x$, and let $x_v$ be an entry with the largest absolute value. If $v$ has $d$ neighbours, $|\lambda|\,|x_v|$ is at most the sum of the $|x_w|$ over these, so at most $d\,|x_v|$. So $|\lambda| \leq d$.

For any axis $x$ of length $1$ let $|x|$ be the list of the absolute values. Then $|\lambda| = |x \cdot Ax| \leq |x| \cdot A|x| \leq \lambda_1$, because no entry of $A$ is negative. Write $\mathbf 1 = \sum c_iq_i$. The number of walks is $\sum\lambda_i^kc_i^2 \leq \lambda_1^k\sum c_i^2 = n\,\lambda_1^k$. On the path with four points there are at most $4\varphi^k$ walks, where one might have expected about $2^k$.
:::

## Exactly one friend in common

At a party any two people have *exactly one* friend in common among the guests. Friendship goes both ways. There are at least three guests.

:::piece friends
:::

*Try to arrange such a party.* Press two people to make them friends, or to end it. The piece looks at all pairs.

:::try windmill
For which numbers of guests do you find an arrangement? What do all of them have in common?
+++ Ours
With $3, 5$ and $7$ guests it can be done. One person is a friend of all, and the others are friends in pairs, like the sails of a windmill. It works for every odd number. Nobody finds a different arrangement.
:::

Is there always such a person, whom all the others know? One may think that with a thousand guests there must be more interesting ways. First two steps that need no numbers.

:::try equal
Show that two guests who are *not* friends have equally many friends.
+++ A hint
Let $u$ and $v$ not be friends. Each friend $x$ of $u$ has exactly one friend in common with $v$.
+++ Ours
Let $u$ and $v$ not be friends. For a friend $x$ of $u$ let $f(x)$ be the one common friend of $x$ and $v$. (As $x$ is a friend of $u$, $x \ne v$.) Then $f(x)$ is a friend of $v$. If $f(x) = f(x') = y$ for two different friends $x$ and $x'$ of $u$, then $u$ and $y$ are both common friends of $x$ and $x'$. And $u \neq y$, because $y$ is a friend of $v$ and $u$ is not. That is forbidden. So different friends of $u$ get different friends of $v$, and $v$ has at least as many friends as $u$. By symmetry they have equally many.
:::

:::try split
Suppose that nobody is a friend of all the others. Show that all guests have equally many friends.
+++ A hint
Put together all guests that can be reached from each other by a chain of pairs who are *not* friends. How many such groups can there be?
+++ Ours
Within a group of this kind all have equally many friends, by the last task. If there is only one group, we are done. Otherwise take one group $S$ and all the others together, $R$. Everybody in $S$ is a friend of everybody in $R$. If both had at least two members, two people in $S$ would have two common friends in $R$. That is forbidden. So one of the two has a single member, and that person is a friend of all the others.
:::

So let everybody have $k$ friends. Now the table speaks. In the place $(i, j)$ of $A^2$ stands the number of common friends of $i$ and $j$. Off the diagonal this is $1$, and on it $k$.

:::try impossible
Show that this can happen only for $k = 2$, with three guests, each a friend of the others. So at every such party there is somebody who is a friend of all.
+++ A hint
$\mathbf 1$ lies along an axis, with the number $k$. What does $A^2$ do with a list that is perpendicular to it?
+++ Another hint
All other numbers have the square $k - 1$. Use that the sum of all numbers of the net is $0$. When can that be, if $\sqrt{k-1}$ is not a whole number, and when if it is?
+++ Ours
Let $\mathbf 1$ be the list of ones again. Each row of $A$ has the sum $k$, so $A\mathbf 1 = k\,\mathbf 1$. Let $x$ be an axis perpendicular to $\mathbf 1$, with the number $\lambda$. The table $A^2$ consists of ones everywhere, and $k - 1$ more on the diagonal. The ones give the sum of the entries of $x$, which is $0$. So $\lambda^2x = A^2x = (k-1)\,x$, and $\lambda = \pm\sqrt{k-1}$.

The sum of all numbers is the sum of the diagonal of $A$, and that is $0$. If $p$ of them are $\sqrt{k-1}$ and $q$ are $-\sqrt{k-1}$, then
$$k + (p - q)\sqrt{k-1} = 0 .$$
So $p \neq q$, and $\sqrt{k-1} = \frac k{q-p}$ is a fraction. The square root of a whole number is a fraction only if it is a whole number $s$. Then $s$ divides $k = s^2 + 1$, so $s$ divides $1$. So $s = 1$ and $k = 2$. Two steps along lines lead from a guest to $k^2 = 4$ ends, twice back to the guest and once to each other one. So there are three guests.
:::

:::law The friendship theorem
If in a finite party of at least three people any two have exactly one common friend, then somebody is a friend of all the others.
:::

Paul Erdős, Alfréd Rényi and Vera Sós proved this in 1966. The question was about people and pairs. The answer came from numbers like $\sqrt{k-1}$ that have to add up to zero. Many have looked for a proof that counts only people, and there are some, but none is as short.

:::answer 1
**What is hidden in a symmetrical table?** You have seen it in a cloud, in a book and in a party. What was the same in all of them, and what did the whole numbers add?
:::

# More than half
@ What happens when one takes something away?

Take a cube, and choose some of its corners. We ask how many chosen neighbours a chosen corner has. If you choose half of the corners well, nobody has a chosen neighbour: take every second corner. Now choose *one more* than half.

:::piece cube
:::

*Press corners to choose them.* At each chosen corner stands the number of its chosen neighbours. Choose more than half of the corners, so that the largest of these numbers is as small as possible. Besides the cube in space there is the one in four dimensions, with sixteen corners, each joined to four others.

:::try half
How small can you make the largest number, with $5$ corners of the cube, and with $9$ corners of the one in four dimensions?
+++ Ours
In both cases $2$, and not less. Look at two opposite faces of the cube. If $5$ corners are chosen, one of the faces has at least three of them, and of three corners of a square one is a neighbour of the two others. The one in four dimensions consists of two cubes side by side. If $9$ corners are chosen, one of the cubes has at least $5$ of them.
:::

And in ten dimensions, with $1024$ corners and $513$ of them chosen? The same thought gives only $2$ again, and nobody can try all choices. For thirty years this was an open question, on which a problem about computers depended. The answer uses what happens to the numbers of a symmetrical table when one strikes out some of its rows and the same columns.

## Numbers between numbers

:::law Interlacing
Let $A$ be a symmetrical table with the numbers $\lambda_1 \geq \lambda_2 \geq \dots \geq \lambda_n$. Strike out some rows and the columns with the same places, so that $m$ remain. Let $\mu_1 \geq \dots \geq \mu_m$ be the numbers of the smaller table. Then for each $i$ from $1$ to $m$
$$\lambda_i \geq \mu_i \geq \lambda_{i + n - m} .$$
:::

If one strikes out a single row and column, this says $\lambda_1 \geq \mu_1 \geq \lambda_2 \geq \mu_2 \geq \dots$, and between any two neighbours of the old numbers lies one of the new.

:::try between
Prove $\lambda_i \geq \mu_i$.
+++ A hint
Read a list for the smaller table as a list for the large one, with $0$ in the places that were struck out. Then $x \cdot Ax$ is the same in both.
+++ Another hint
All mixtures of the first $i$ axes of the small table have $x \cdot Ax \geq \mu_i|x|^2$. Which lists have $x \cdot Ax \leq \lambda_i|x|^2$? Must there be one that belongs to both?
+++ Ours
Let $p_1, \dots, p_m$ be the axes of the small table, filled up with zeros, and $q_1, \dots, q_n$ those of the large one. For a mixture $x$ of $p_1, \dots, p_i$ the number $x \cdot Ax$ is $|x|^2$ times an average of $\mu_1, \dots, \mu_i$, so at least $\mu_i|x|^2$. For a mixture $x$ of $q_i, \dots, q_n$ it is at most $\lambda_i|x|^2$.

There are $i$ lists $p$ and $n - i + 1$ lists $q$, together $n + 1$ lists of $n$ numbers. So there is a relation between them, in which not all multiples are $0$. Bring the $q$ to the other side. Then a mixture $x$ of the $p$ is equal to a mixture of the $q$, and $x$ is not $0$, because the $p$ are perpendicular to each other, and so are the $q$. For this $x$ we have $\mu_i|x|^2 \leq x \cdot Ax \leq \lambda_i|x|^2$.
:::

The other inequality is this one for the table $-A$, whose numbers are $-\lambda_n \geq \dots \geq -\lambda_1$. All that was used is a count: there is no room for $n + 1$ independent lists.

## Signs on the cube

The net of the cube in $n$ dimensions has $2^n$ points, and its largest number is $n$. But the plain table does not help here. Hao Huang had the idea, in 2019, to give *signs* to the lines. Begin with $n = 1$, and go on:
$$A_1 = \begin{pmatrix} 0 & 1\\ 1 & 0\end{pmatrix}, \qquad A_{n+1} = \begin{pmatrix} A_n & I\\ I & -A_n\end{pmatrix} .$$
Here $I$ has ones on the diagonal and zeros elsewhere. The cube in $n + 1$ dimensions consists of two cubes in $n$ dimensions whose corners are joined in pairs. So without the signs $A_{n+1}$ is the table of its net.

:::try signed
Show that $A_n^2$ has $n$ on the diagonal and $0$ elsewhere. What are the numbers of $A_n$, and how often does each occur?
+++ Ours
For $n = 1$ one sees it. Multiply the blocks:
$$A_{n+1}^2 = \begin{pmatrix} A_n^2 + I & A_n - A_n\\ A_n - A_n & I + A_n^2\end{pmatrix} .$$
So if $A_n^2$ is $n$ times $I$, then $A_{n+1}^2$ is $n + 1$ times $I$. So for each axis $\lambda^2 = n$, and $\lambda = \pm\sqrt n$. The sum of the numbers is the sum of the diagonal, $0$. So $\sqrt n$ and $-\sqrt n$ occur equally often, $2^{n-1}$ times each.
:::

:::try huang
Choose more than half of the $2^n$ corners. Show that some chosen corner has at least $\sqrt n$ chosen neighbours.
+++ A hint
Strike out the corners that are not chosen. How large is $\mu_1$?
+++ Another hint
Let $x$ be an axis for $\mu_1$, and look at the entry of $x$ with the largest absolute value.
+++ Ours
Let $m \geq 2^{n-1} + 1$ corners be chosen. By interlacing $\mu_1 \geq \lambda_{1 + 2^n - m}$. The place $1 + 2^n - m$ is at most $2^{n-1}$, and there stands $\sqrt n$. So $\mu_1 \geq \sqrt n$.

Let $x$ be an axis of the smaller table for $\mu_1$, and let $x_v$ be an entry with the largest absolute value. The rule for the axis says that $\mu_1x_v$ is the sum of the entries at the chosen neighbours of $v$, each with some sign. If there are $d$ of them, then $\mu_1|x_v| \leq d\,|x_v|$, so $d \geq \mu_1 \geq \sqrt n$.
:::

:::law More than half of a cube (Huang)
If one chooses more than half of the corners of the cube in $n$ dimensions, some chosen corner has at least $\sqrt n$ chosen neighbours.
:::

In four dimensions this gives $2$, and in three $\sqrt3$, so $2$ again. It had been known since 1988 that one cannot promise more than $\sqrt n$, rounded up. The short proof decided at one stroke that several ways of measuring how touchy a function of yes and no is are not very far apart.

# A net draws itself
@ How should one draw a net?

Somebody gives you a list of points and lines and no picture. Where should the points stand, so that one sees what the net is like?

:::piece drawing
:::

*At first the points lie anywhere.* In one step every point goes a little towards its neighbours. If nothing else were done, all would end in one place. So after each step the picture is brought back to its old size, in both directions. Make many steps.

To understand this, let each point $i$ have a number $x_i$, and let us measure how much the numbers differ along the lines, by the sum of $(x_i - x_j)^2$ over all lines $ij$.

:::try laplace
Show that this sum is $x \cdot Lx$ with a symmetrical table $L$. When is it $0$? How can one read from the numbers of $L$ into how many pieces the net falls?
+++ Ours
$(x_i - x_j)^2 = x_i^2 + x_j^2 - 2x_ix_j$. So $L$ has on the diagonal the number of neighbours of each point, and in the place $(i, j)$ stands $-1$ if the two are joined, and otherwise $0$. The sum is $0$ exactly if $x_i = x_j$ along each line, so if $x$ is constant on every piece of the net.

As $x \cdot Lx$ is never negative, all numbers of $L$ are at least $0$. If $Lx = 0$, then $x \cdot Lx = 0$, and $x$ is constant on the pieces. Conversely such a list has $Lx = 0$. For each piece take the list with $1$ on it and $0$ elsewhere. These are independent, and all others are mixtures of them. So the number $0$ occurs as often as there are pieces.
:::

Let the net now be in one piece, and let $0 = \lambda_1 < \lambda_2 \leq \lambda_3 \leq \dots$ be the numbers of $L$, this time from the smallest on. The axis for $\lambda_1$ is $\mathbf 1$, with the same number everywhere. A drawing in the plane is a pair of lists, $x$ for the places from left to right and $y$ for the heights. We put the centre in the middle: $x$ and $y$ are perpendicular to $\mathbf 1$. We want the same size in both directions, $|x| = |y| = 1$, and the two should not say the same thing, $x \cdot y = 0$.

:::law The picture with the shortest lines
Among all such drawings of a net in one piece with at least three points, the sum of the squares of the lengths of all lines is least if $x$ and $y$ are axes of $L$ for $\lambda_2$ and $\lambda_3$. The least sum is $\lambda_2 + \lambda_3$.
:::

:::try shortest
Prove it.
+++ A hint
Write $x$ and $y$ in the axes of $L$. What is the sum of the squares of the two parts that belong to the same axis?
+++ Ours
The sum of the squares of the lengths is $x \cdot Lx + y \cdot Ly$. Let $x = \sum a_iq_i$ and $y = \sum b_iq_i$. As both are perpendicular to $\mathbf 1$, we have $a_1 = b_1 = 0$. So the sum is $\sum_{i \geq 2}\lambda_iw_i$ with $w_i = a_i^2 + b_i^2$. All $w_i$ together have the sum $|x|^2 + |y|^2 = 2$. And no $w_i$ is larger than $1$: here $a_i = q_i \cdot x$ and $b_i = q_i \cdot y$ are the parts of $q_i$ in two perpendicular directions, and $q_i$ has length $1$.

So we distribute the weight $2$, at most $1$ on each place. The sum is least if the places with the smallest numbers are filled, $w_2 = w_3 = 1$. It is $\lambda_2 + \lambda_3$, and one reaches it with $x = q_2$ and $y = q_3$.
:::

Kenneth Hall had this thought in 1970. In the piece nobody calculates axes. In one step $x$ is replaced by $x - hLx$, with a small number $h$. This multiplies the part along $q_i$ by $1 - h\lambda_i$. So the parts with large $\lambda_i$ die out quickly, and what lasts longest is $q_2$ and $q_3$. Bringing the picture back to its size keeps them from dying too.

:::try cut
Among the nets of the piece there is one that falls into two halves that hang together by two lines only. One sees it in the drawing at once. Show why: if one can divide the $n$ points into two parts with $s$ and $n - s$ points and only $c$ lines between them, then
$$\lambda_2 \leq \frac{c\,n}{s\,(n - s)} .$$
+++ A hint
$\lambda_2$ is the least value of $x \cdot Lx$ for lists of length $1$ perpendicular to $\mathbf 1$. Choose a list that is constant on both parts.
+++ Ours
Put $x = n - s$ on the first part and $x = -s$ on the second. The sum of the entries is $s(n-s) - (n-s)s = 0$. The square of the length is $s(n-s)^2 + (n-s)s^2 = s(n-s)\,n$. Only the $c$ lines between the parts contribute to $x \cdot Lx$, each with $n^2$. So
$$\lambda_2 \leq \frac{x \cdot Lx}{|x|^2} = \frac{c\,n^2}{s\,(n-s)\,n} = \frac{c\,n}{s\,(n-s)} .$$
:::

If there is a thin place, $\lambda_2$ is small, and its axis is nearly constant on both sides of it. To look for the thin place directly one would have to try all ways to divide the points, and their number doubles with every point. The axis finds good ones quickly. In this way one divides large calculations among many computers, and pictures into things.

:::answer 2
**What is hidden in a symmetrical table?** Now you have changed tables, made them smaller, and let them calculate themselves. What can you say about the numbers and the axes that you could not say before?
:::

# Without the mirror
@ What was the symmetry good for?

Let us give up the one condition. In the plane a table that is not symmetrical may turn every direction, as a turn by ten degrees does. Then there is no real axis at all. Or it may push: $(x, y) \mapsto (x + y, y)$.

:::try shear
Show that this push has only one axis, up to multiples.
+++ Ours
Let $(x + y, y) = \lambda(x, y)$, and not both be $0$. If $y \neq 0$, then $\lambda = 1$ and $x + y = x$, so $y = 0$, a contradiction. So $y = 0$, and the direction is that of $(1, 0)$. There is no second one, and still less one that is perpendicular to it.
:::

With complex numbers one can repair the turns, but not the push. And there is something worse, which one notices only when one calculates.

## A touch

Take the table with eight rows that sends the list $x_1, \dots, x_8$ to $x_2, x_3, \dots, x_8, 0$. Every list is $0$ after eight steps, so the only number of the table is $0$. Now write a tiny number $\varepsilon$ into the corner that is farthest from the diagonal, so that the last entry becomes $\varepsilon x_1$.

:::piece touch
:::

*Choose how small the touch is.* On the left you see the numbers of this table, some of them complex. On the right a symmetrical table is touched in the same corner and in the opposite one: at first it is the table of the path with eight points. The small lines show where the numbers were before the touch.

:::try eighth
Calculate the numbers of the touched table. How large are they for $\varepsilon = 10^{-8}$?
+++ Ours
$\lambda x_1 = x_2$, $\lambda x_2 = x_3$, and so on, and $\lambda x_8 = \varepsilon x_1$. So $x_8 = \lambda^7x_1$ and $\lambda^8x_1 = \varepsilon x_1$. If $x_1$ were $0$, all entries would be. So $\lambda^8 = \varepsilon$. These are eight numbers on a circle with the radius $\varepsilon^{1/8}$. For $\varepsilon = 10^{-8}$ the radius is $\frac1{10}$. The error has grown ten million times.
:::

:::try calm
Symmetrical tables are calm. Let $A$ and $B$ be symmetrical, and let $|x \cdot Ax - x \cdot Bx| \leq \varepsilon$ for all lists $x$ of length $1$. Let $\lambda_1 \geq \lambda_2 \geq \dots$ and $\mu_1 \geq \mu_2 \geq \dots$ be their numbers. Show that $|\lambda_i - \mu_i| \leq \varepsilon$ for all $i$.
+++ A hint
The proof of interlacing found a list that belongs to two families at once.
+++ Ours
The first $i$ axes of $A$ and the last $n - i + 1$ axes of $B$ are together $n + 1$ lists. So as before there is a list $x$ of length $1$ that is a mixture of both kinds. For it $x \cdot Ax \geq \lambda_i$ and $x \cdot Bx \leq \mu_i$. So $\lambda_i - \mu_i \leq x \cdot Ax - x \cdot Bx \leq \varepsilon$. Exchange $A$ and $B$ for the other direction.
:::

This is why one can trust the axes of measured clouds. If the table is a little wrong, its numbers are only a little wrong. The *axes* themselves are less calm: if two numbers are almost equal, a small touch can turn their axes far round.

## What the numbers do not tell

In a net, the numbers know how many points there are, how many lines, and how many triangles. Do they know the net?

:::try twins
Compare the star, one point joined to four others, with a net that consists of a square and a fifth point without lines. Show that they have the same numbers.
+++ Ours
The star: put $2$ into the middle and $1$ at the four others. The rule holds with $\lambda = 2$, since $2 \cdot 2 = 4$ and $2 \cdot 1 = 2$. With $-2$ in the middle it holds with $\lambda = -2$. The sum of the squares of all numbers is twice the number of lines, $8$, and these two have used it up. So the other three are $0$.

The square has $1, 1, 1, 1$ with $\lambda = 2$ and $1, -1, 1, -1$ with $\lambda = -2$, and again the sum of the squares is $8$. So the numbers are $2, 0, 0, 0, -2$ both times.
:::

So the numbers of this table do not even know whether the net hangs together. Of course the numbers *and* the axes together know everything, because $A$ can be calculated from them.

## Endless lists

What if the list is not finite? Replace the lists by continuous functions on the segment from $0$ to $1$, and the sum of products by the integral $\int_0^1 f(t)\,g(t)\,dt$. Let the "table" multiply a function by $t$, so that $f(t)$ becomes $t\,f(t)$. It is symmetrical: $\int f \cdot (tg) = \int (tf) \cdot g$.

:::try noaxis
Show that it has no axis at all.
+++ Ours
Let $t\,f(t) = \lambda f(t)$ for all $t$. Then $f(t) = 0$ for every $t \neq \lambda$, and as $f$ is continuous, also at $\lambda$ itself. So $f$ is $0$, and this is not a direction.
:::

Our proof breaks at one word. We looked for the directions in which the rest is *least*, and there was one because the set of all choices is closed and bounded, in a space with finitely many places. Here the functions of length $1$ do not have this property. The value of $\int t\,f(t)^2\,dt$ comes as near to $1$ as one likes, if $f$ crowds together at the right end, and never reaches it. The direction that one is looking for runs away. And yet the table is as quiet as possible: it stretches each place $t$ by its own number. There are axes, one might say, but no function is so thin that it lies along one of them.

:::read R:dev.lin.spectral.infinite.one-entry-for-each-number | What becomes of the diagonal in infinite dimension?
There one finds what takes the place of the axes.
:::

# Your turn
@ Which symmetrical table is it?

In each of these problems a symmetrical table has to be found or looked at from the right side.

## Four problems

:::try strangers
**Strangers.** In a town everybody has exactly $d \geq 2$ friends. Two people who are friends have no common friend. Two who are not friends have exactly one. Show that the town has $d^2 + 1$ people, and that $d$ can only be $2$, $3$, $7$ or $57$.
+++ A hint
What is $A^2 + A$?
+++ Another hint
Axes perpendicular to $\mathbf 1$ have numbers with $\lambda^2 + \lambda = d - 1$. Again the sum of all numbers is $0$. Distinguish whether $\sqrt{4d - 3}$ is a whole number.
+++ Ours
Count from one person: $d$ friends, and each has $d - 1$ other friends. All of these are different, because two of the friends have no other common friend than the first person, and everybody in town is reached. So there are $1 + d + d(d-1) = d^2 + 1$ people.

$A^2$ has $d$ on the diagonal, $0$ for friends and $1$ for strangers. So $A^2 + A$ has $d$ on the diagonal and $1$ elsewhere. For an axis perpendicular to $\mathbf 1$ we get $\lambda^2 + \lambda = d - 1$, so $\lambda = \frac{-1 \pm r}2$ with $r = \sqrt{4d-3}$. Let the two occur $a$ and $b$ times. Then $a + b = d^2$, and the sum of all numbers is
$$d - \frac{d^2}2 + \frac{(a - b)\,r}2 = 0 .$$
If $r$ is not a whole number, it is not a fraction, so $a = b$, and $d = \frac{d^2}2$, that is $d = 2$. If $r$ is a whole number, then $d = \frac{r^2 + 3}4$, and the equation says that $r$ divides $d^2 - 2d$. Then $r$ divides $16(d^2 - 2d) = (r^2 + 3)(r^2 - 5)$ as well, so it divides $15$. The values $r = 1, 3, 5, 15$ give $d = 1, 3, 7, 57$, and $d = 1$ was excluded.
:::

:::try party
**Nobody knows anybody.** At a party of $n$ guests everybody has exactly $d \geq 1$ friends. Let $-s$ be the smallest number of the table. Show that a group in which no two are friends has at most $\frac{ns}{d + s}$ members. What does it say for a ring of five, and for the town with $d = 3$?
+++ A hint
Let the group have $k$ members. Take the list with $1$ for its members and $0$ for the others, and make it perpendicular to $\mathbf 1$.
+++ Ours
Let $g$ be this list, and $x = g - \frac kn\mathbf 1$. Then $g \cdot Ag = 0$, because no two are friends. Further $\mathbf 1 \cdot Ag = d\,k$ and $\mathbf 1 \cdot A\mathbf 1 = dn$. So
$$x \cdot Ax = 0 - \frac{2k}n\,dk + \frac{k^2}{n^2}\,dn = -\frac{dk^2}n .$$
And $|x|^2 = k - \frac{k^2}n$. As $x \cdot Ax \geq -s\,|x|^2$, we get $dk^2 \leq s\,(kn - k^2)$, so for $k > 0$ we have $dk \leq s\,(n - k)$, and $k \leq \frac{ns}{d+s}$.

In the ring of five $-s = -\frac{1 + \sqrt5}2$, and the bound is $\frac{5 \cdot 1.618\dots}{3.618\dots} = 2.236\dots$, so at most $2$. In the town with $d = 3$ there are ten people, the numbers are $3$, $1$ and $-2$, and the bound is $\frac{20}5 = 4$. Both are the true values.
:::

:::try hold
**Hold the middle.** Seven equal weights hang in a row between two walls, joined to each other and to the walls by eight equal springs. The squares of the pitches with which they can swing are, up to a factor, the numbers of the table with $2$ on the diagonal, $-1$ beside it and $0$ elsewhere. Now somebody holds the middle weight. Show that the chain keeps three of its seven pitches, and loses the others.
+++ A hint
To hold a weight is to strike out its row and column. What is left?
+++ Another hint
What is left are two equal chains with three weights. So each number occurs twice. Use interlacing.
+++ Ours
If the middle weight is held, the table falls into two equal tables for three weights. So the six new numbers are $\alpha, \alpha, \beta, \beta, \gamma, \gamma$, where $\alpha > \beta > \gamma$ are the numbers of the chain with three weights. (They are $2 + \sqrt2$, $2$ and $2 - \sqrt2$.) By interlacing one of the old numbers lies between $\alpha$ and $\alpha$, so it is $\alpha$, and in the same way $\beta$ and $\gamma$ are among the old ones.

The old numbers are seven different ones: in an axis the first entry decides all others, one after the other, and it is not $0$. So two axes with the same number would be multiples of each other. So exactly three of the old pitches are still there. They belong to the axes in which the middle weight rests anyway.
:::

:::try flat
**All alike.** We have turned a table until everything was on the diagonal. Now do the opposite. Let the diagonal of a symmetrical table have the sum $0$. Show that one can find perpendicular directions in which the whole diagonal consists of zeros. What does it say about a cloud in space?
+++ A hint
It is enough to find one direction $u$ with $u \cdot Au = 0$, and to go on with what is perpendicular to it.
+++ Ours
If the table has one row, it is $0$ already. Otherwise some entry of the diagonal is at least $0$ and some is at most $0$. So for two of the directions $e_i$ and $e_j$ we have $e_i \cdot Ae_i \geq 0 \geq e_j \cdot Ae_j$. Turn from the one to the other. On the way $u \cdot Au$ changes continuously, so there is a direction $q_1$ of length $1$ with $q_1 \cdot Aq_1 = 0$. Complete it to perpendicular directions $q_1, \dots, q_n$ of length $1$. The sum of the diagonal has not changed, so the table for $q_2, \dots, q_n$ has the sum $0$ too, and it has one row less. Go on with it.

For a cloud with the table $A$ take a third of the sum of the diagonal, and subtract it from each entry of the diagonal. The new table has the sum $0$. In the directions that we find the cloud has the *same spread* along all three. So every cloud, however long and thin, can be put into a cubic box in such a way that it is equally spread along the three edges.
:::

## Still open

**Fifty-seven.** For $d = 2$ the town of strangers is the ring of five. For $d = 3$ there is one with ten people, Petersen's net, and for $d = 7$ one with fifty. Alan Hoffman and Robert Singleton found this in 1960. Whether there is a town with $57$ friends for each and $3250$ people, nobody knows. The numbers allow it. A paper of 2020 claimed that there is none, but others looked at the argument and found that it seems not to be correct. In 2026 it was shown that such a net could have no symmetry that is its own inverse, apart from the one that does nothing.

**Do the numbers know the net?** Very different nets can have the same numbers, as the star and the square with a point show. But for large $n$ this may be a rare exception. Willem Haemers has conjectured that almost all nets are determined by the numbers of their table. It is not proved. If one is also told the numbers of the opposite net, in which exactly the others are joined, then a manuscript of October 2026 claims a proof.

:::answer 3
**What is hidden in a symmetrical table?** Answer for the last time. Say what is always there, what follows from it in a cloud, a body and a net, and what is lost without the symmetry.
:::

:::ours
**Our answer.** Directions that it does not mix. A symmetrical table with $n$ rows has $n$ axes, perpendicular to each other, and stretches each by its own number. One finds them by turning away what stands beside the diagonal, and one needs nothing but $a_{ij} = a_{ji}$. From this comes the right angle that nobody has put into the cloud, and the middle axis about which no book spins calmly.

The axes answer questions about directions, *which is the longest, what is a good picture, where is the thin place*. The numbers answer questions about counting. Their powers add up to walks, and because these are whole, a party with one common friend for each pair must have a centre. And the numbers behave well when the table is changed. Strike something out, and the new ones lie between the old. Touch it, and they move no more than the touch is large. From the first of these it follows that more than half of a cube is never sparse.

Without the symmetry there may be no axes, or too few, and a touch that nobody can measure may throw the numbers far away. In endless dimension the symmetry remains and the axes may be missing, since nothing stops a direction from running away. And even at home the numbers alone do not know everything. A star and a square with a lonely point have the same.
:::
