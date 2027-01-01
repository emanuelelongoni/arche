title: Hold still
question: When do rods hold a thing still?
design: grassmann
needs: vectors in space with the inner product and the cross product; determinants; systems of linear equations, rank and dimension
colour: #8c2f39
form: chapters

# Three rods for a plate
@ How can a plate escape from three rods?

A round plate lies on a table. It can slide in every direction, and it can turn. Three rods shall stop it. Each **rod** is stiff. One end is fixed to the table by a pin, the other end is fixed to the plate by a pin, and at both ends the rod can turn freely.

We look at one instant only. Which velocities can the points of the plate have, so that no rod becomes longer or shorter in this instant? If only the velocity $0$ is left for every point, the plate is held. One rod is not enough for this, and two are not. With three it depends on how they stand.

:::piece plate
:::

*Pull the outer ends of the rods.* At the beginning the plate is held. Find a position of the rods in which other velocities are left. Then arrows show one of them. While you pull, the rod may change its length. Then it is stiff again. The thin lines are the rods, prolonged in both directions.

:::try onerod
Look at a single rod first. The plate begins to move, and the pin on the plate gets some velocity. Which velocities does the rod allow?
+++ A hint
The rod can turn about its outer end. On which curve does the inner end run?
+++ Ours
The inner end stays at the same distance from the outer one. So it runs on a circle about the outer end, and it starts at a right angle to the rod. The rod allows exactly the velocities that are perpendicular to it, and velocity $0$. If $d$ is a vector along the rod and $v$ the velocity of the pin, the condition is $d \cdot v = 0$.
:::

We shall say that the rods **hold** a thing if they allow only one state: every point has the velocity $0$. If they do not hold it, we also call it **loose**. Again this speaks about one instant only. Arrows in a picture do not promise that the thing really goes on moving. Whether a thing that is held in this sense really cannot move, and whether one that is not held really can, are questions of their own.

What velocities can a whole plate have? Its points do not move independently, since the plate is stiff.

:::try stiff
Let $v(x)$ be the velocity of the point $x$ of the plate. Show that $(v(x) - v(y)) \cdot (x - y) = 0$ for any two points $x$ and $y$.
+++ A hint
Imagine a rod between $x$ and $y$.
+++ Ours
The distance of $x$ and $y$ stays the same. So $|x - y|^2 = (x-y)\cdot(x-y)$ has the derivative $0$, and this derivative is $2\,(v(x) - v(y)) \cdot (x - y)$.
:::

We shall see that two velocities determine all the others. Suppose that some point $c$ has velocity $0$. Then every other point $x$ has a velocity perpendicular to $x - c$. If not all points have the velocity $0$, this looks like a turn about $c$, and it is one:

:::try centre
Let $J$ be the quarter turn to the left, $J(x_1, x_2) = (-x_2, x_1)$. Show that for every velocity of the plate there are a vector $t$ and a number $\omega$ with $v(x) = t + \omega J x$ for all $x$. Then show: either all points have the same velocity, or exactly one point of the plane has velocity $0$. (Choose the origin and the unit so that $0$, $(1,0)$ and $(0,1)$ lie on the plate, and imagine the plate continued to the whole plane.)
+++ A hint
Put $t = v(0)$ and look at $w(x) = v(x) - t$. What do you know about $w(e_1)$ and $w(e_2)$, where $e_1 = (1,0)$ and $e_2 = (0,1)$?
+++ Another hint
A vector in the plane is known if one knows its products with $e_1$ and with $e_2$.
+++ Ours
The differences of the $w(x)$ are those of the $v(x)$, so $w$ satisfies the same rule, and $w(0) = 0$. With $y = 0$ the rule gives $w(x) \cdot x = 0$. So $w(e_1) = \omega J e_1$ and $w(e_2) = \omega' J e_2$ with two numbers. The rule for $e_1$ and $e_2$ says
$$\begin{aligned} 0 &= (\omega J e_1 - \omega' J e_2) \cdot (e_1 - e_2) \\ &= \omega' - \omega . \end{aligned}$$
So $\omega' = \omega$. Now let $x$ be any point. The rule for $x$ and $e_1$ gives $w(x) \cdot e_1 = -w(e_1) \cdot x$, because $w(x) \cdot x$ and $w(e_1) \cdot e_1$ are $0$. In the same way $w(x) \cdot e_2 = -w(e_2) \cdot x$. So $w(x)$ is determined by $\omega$. As $\omega J x$ satisfies the same equations, $w(x) = \omega J x$.

If $\omega = 0$, all points have the velocity $t$. If $\omega \ne 0$, then $t + \omega J x = 0$ has exactly one solution, since $J$ can be undone.
:::

So at each instant a plate that moves either **shifts** or **turns about one point**. The point may lie far outside the plate: then no point of the plate itself has velocity $0$. It may also be another one a moment later.

Now the rods can be asked one at a time. When does a rod allow a turn about $c$? The pin at $a$ moves perpendicular to $a - c$. The rod allows this exactly if $a - c$ has the direction of the rod, or if $a = c$. *In words: the rod does not notice a turn about any point of its own line.* A shift is not noticed if it is perpendicular to the rod.

:::law Three rods for a plate
Three rods hold a plate exactly if their lines have no common point and do not all have the same direction. (Lines with the same direction are parallel, or they are the same line.)
:::

:::try threelines
Prove this. Then explain why two rods never hold a plate.
+++ Ours
If the rods allow a velocity that is not $0$, it is a turn about some point $c$ or a shift. In the first case all three lines run through $c$. In the second case all three are perpendicular to the shift, so they all have the same direction. Conversely, if the lines have a common point, a turn about it is allowed, and if they all have the same direction, a shift perpendicular to it is allowed.

Two lines always have a common point or the same direction.
:::

In your hands the three lines had to be brought to one point, or all had to get the same direction. That is a rare accident, and it is easy to build by mistake: three rods that all point to the middle look very orderly.

:::answer 0
**When do rods hold a thing still?** For a plate three rods can do it, if their lines have no common point and do not all have the same direction. What do you expect for a block in space? How many rods, and what must not happen? Write down a guess.
:::

# Six rods for a block
@ How many numbers does it take to say how a block moves?

A block hangs in space. In space a velocity has three components, and there are more ways to turn. We need to know all velocities that a stiff body can have. The rule is the same as before: $(v(x) - v(y)) \cdot (x-y) = 0$.

:::try motions
Show that for every velocity of a body in space there are two vectors $t$ and $\omega$ with
$$v(x) = t + \omega \times x$$
for all points $x$. Conversely, does each choice of $t$ and $\omega$ satisfy the rule?
+++ A hint
As for the plate, put $t = v(0)$ and $w(x) = v(x) - t$. Show $w(x) \cdot y = -w(y) \cdot x$.
+++ Another hint
Write down the three vectors $w(e_1)$, $w(e_2)$, $w(e_3)$ as the columns of a table. What does the table look like?
+++ Ours
$w(x) \cdot x = 0$ for all $x$, by the rule for $x$ and $0$. Then the rule for $x$ and $y$ says $w(x) \cdot y + w(y) \cdot x = 0$. So the table of the numbers $w(e_j) \cdot e_i$ has zeros on the diagonal and changes its sign when it is turned over at the diagonal. Such a table is called skew-symmetric. It has only three free numbers. Call them so that it is
$$\begin{pmatrix} 0 & -\omega_3 & \omega_2 \\ \omega_3 & 0 & -\omega_1 \\ -\omega_2 & \omega_1 & 0 \end{pmatrix} .$$
Its columns are $\omega \times e_1$, $\omega \times e_2$, $\omega \times e_3$. For any $x$ we have $w(x) \cdot e_i = -w(e_i) \cdot x$, and $\omega \times x$ satisfies the same equations. So $w(x) = \omega \times x$.

Conversely $(\omega \times (x - y)) \cdot (x - y) = 0$ always holds, because a cross product is perpendicular to its factors.

(The proof uses the points $0, e_1, e_2, e_3$. If the block does not contain them, imagine them fixed to it.)
:::

So the velocity of a block is described by six numbers, three in $\omega$ and three in $t$. We call the pair $(\omega, t)$ a **motion**. It always means the state in one instant. The vector $\omega$ has to do with the turning. If it is not $0$, its direction is the direction of the axis, and its length says how fast. The next two chapters will show this.

And what does a rod say? Let it be fixed to the block at the point $a$, and let $d \ne 0$ be a vector along it. It allows the motion if $d \cdot (t + \omega \times a) = 0$. Since $d \cdot (\omega \times a) = \omega \cdot (a \times d)$, this is

$$d \cdot t + (a \times d) \cdot \omega = 0 .$$

*One rod, one linear equation for six numbers.* The coefficients are the six numbers $(d,\; a \times d)$.

:::try along
A rod is fixed to the block at $a$. Somebody fixes it at another point $a + sd$ of the same line instead. What changes?
+++ Ours
Nothing. $(a + sd) \times d = a \times d$, because $d \times d = 0$. So only the line of the rod counts, not the place on it. The length of the rod does not matter, and neither does the side on which it goes away.
:::

:::law Six rods for a block
Fewer than six rods never hold a block. Six rods hold it exactly if the determinant of the table with the six rows $(d,\; a \times d)$ is not $0$.
:::

This is a theorem on linear equations. Fewer than six equations for six numbers, each with $0$ on the right, always have a solution that is not $0$. Six equations have only the solution $0$ exactly if the determinant is not $0$.

But a determinant with six rows says little to the eye. Take a simple block, the cube with the corners $(x, y, z)$, where each coordinate is $0$ or $1$. Let each rod start at a corner of the cube, in the direction of an edge, and end at a fixed point outside. Only its line counts. So there are twelve possible lines, one for each edge.

:::piece rods
:::

*Press edges to put rods there. Hold the block with six of them.* The corner $(0,0,0)$ is in front, below. The arrows at the corners show one of the motions that are still left.

:::try equations
Write down the equation for a rod along an edge in the direction $x$. It has the points $(\cdot, y, z)$ with fixed $y$ and $z$. Then do it for the other two directions.
+++ A hint
Only the first coordinate of the velocity matters for this rod.
+++ Ours
The first coordinate of $t + \omega \times a$ must be $0$. For the edge with $y$, $z$ this is
$$t_1 + \omega_2 z - \omega_3 y = 0 .$$
For an edge in the direction $y$, with $x$ and $z$, it is $t_2 + \omega_3 x - \omega_1 z = 0$. For one in the direction $z$, with $x$ and $y$, it is $t_3 + \omega_1 y - \omega_2 x = 0$.
:::

:::try threetwoone
Put three rods in the direction $x$, two in the direction $y$ and one in the direction $z$. When do they hold the block?
+++ A hint
What do the three rods in the direction $x$ say about $t_1$, $\omega_2$ and $\omega_3$?
+++ Ours
Three of the four edges in the direction $x$ stand at three corners of a square, seen along $x$. The equation $t_1 + \omega_2 z - \omega_3 y = 0$ holds at three corners $(y,z)$. Subtract: along one side only $y$ changes, so $\omega_3 = 0$. Along the other side only $z$ changes, so $\omega_2 = 0$. Then $t_1 = 0$.

Now the rods in the direction $y$ say $t_2 - \omega_1 z = 0$. If the two have different $z$, it follows that $\omega_1 = 0$ and $t_2 = 0$. Then the last rod gives $t_3 = 0$, wherever it stands. If the two have the same $z$, then $\omega_1$ and $t_2 = \omega_1 z$ can still be chosen, and the last rod gives only one equation, $t_3 = -\omega_1 y$. So the block is not held.

So the answer is: exactly if the two rods in the direction $y$ do not have the same height $z$.
:::

:::try fourparallel
Can six rods hold the block if four of them run in the same direction?
+++ Ours
No. The four edges in the direction $x$ give equations for the three numbers $t_1, \omega_2, \omega_3$ only. So at most three of these four equations are independent. The two other rods give two more. So at most five of the six equations are independent, and some motion is left.
:::

There are $924$ ways to choose six of the twelve edges. A calculation of all determinants shows that $500$ of them hold the block, and $424$ do not. So nearly half of all choices fail. *It is not enough to count.* There must be something to see, as there was for the plate.

:::found
A motion is a pair $(\omega, t)$, six numbers. A rod is a line, and it says one linear equation. Six rods can hold a block, and often they do not.
:::

# What a turn does not notice
@ Which rods are useless against a turning door?

A door turns about the line of its hinges. Push against the door with your finger in the direction of this line, straight up: nothing happens. Push towards the line, from the edge of the door: nothing happens either. Only a push that passes the line at a distance, and not in its direction, turns the door.

Let us calculate this. A **turn** about a line $g$ is a motion that is not $0$ and in which all points of $g$ have the velocity $0$.

:::try turnnumbers
Let the line $g$ run through the point $c$ in the direction $\omega$. Which motion $(\omega, t)$ is the turn about $g$? What is remarkable about the six numbers?
+++ A hint
The velocity at $c$ is $0$.
+++ Ours
$t + \omega \times c = 0$, so $t = -\omega \times c = c \times \omega$. The six numbers are
$$(\omega,\; c \times \omega) .$$
These are the same six numbers that a *rod* along $g$ has, with the direction $\omega$ instead of $d$. All points $c + s\omega$ of $g$ have velocity $0$, and no others, because $\omega \times (x - c) = 0$ only if $x - c$ is a multiple of $\omega$.
:::

*A turn and a rod are written with the same six numbers, because each belongs to a line.* And the condition treats them alike. For the rod $(d, m)$ with $m = a \times d$ and the turn $(\omega, t)$ with $t = c \times \omega$ it is

$$d \cdot t + m \cdot \omega = 0 .$$

If one exchanges the two lines, nothing changes.

:::law What a turn does not notice
A rod allows the turn about a line $g$ exactly if the line of the rod and $g$ have a common point or are parallel.
:::

:::try meet
Prove this law. Begin with what must be shown for the vectors $d$, $\omega$ and $a - c$.
+++ A hint
$d \cdot (\omega \times (a - c))$ is a determinant with three rows.
+++ Another hint
When do three vectors lie in one plane? Treat the case that $d$ and $\omega$ are parallel first.
+++ Ours
The velocity at $a$ is $\omega \times (a - c)$. So the condition is $d \cdot (\omega \times (a-c)) = 0$. This is the determinant of $d$, $\omega$ and $a - c$, and it is $0$ exactly if the three vectors are dependent.

If $d$ and $\omega$ are parallel, they are dependent, and the lines are parallel or equal. If $d$ and $\omega$ are not parallel, the three are dependent exactly if $a - c = pd + q\omega$ with two numbers $p,q$. This says $a - pd = c + q\omega$. On the left stands a point of the rod's line, and on the right a point of $g$. So it says that the two lines have a common point.
:::

If one counts parallel lines as lines that meet at infinity, there is only one case.

The six numbers are known in linear algebra. They are called the **Plücker coordinates** of the line. Write the point $a$ as $(1,a)$ and the direction $d$ as $(0,d)$, two vectors in $\mathbb R^4$. Then $(d,\; a \times d)$ are, up to the order and one sign, the coordinates of their product $(1,a) \wedge (0,d)$, [the same product that describes a rope with a force](R:dev.lin.wedge.sums.two-ropes). The product does not change if $a$ moves along the line. And the law says when the product of two such products is $0$.

Now one can see many failures with the bare eye. *If some line meets the line of each rod or is parallel to it, the block can turn about this line.* It may meet some of them and be parallel to others.

:::try baddesigns
Find the line in each case.

1. Three rods go away from one corner of the block, and three from another corner.
2. Every rod lies in one of two planes, and the two planes cross.
3. A table stands on four upright legs, and two more rods go from the table top to one point of the wall.
+++ Ours
1. The line through the two corners. The rods at each corner meet it there.
2. The line in which the two planes cross. Any line in one of these planes meets it or is parallel to it.
3. The upright line through the point on the wall. The legs are parallel to it, and the two rods meet it.
:::

:::try findline
The block with the corners $0$ and $1$ has rods along six edges:
$$\begin{array}{ll} \text{along } x: & (y,z) = (0,0),\,(0,1),\,(1,0) \\ \text{along } y: & (x,z) = (0,0),\,(1,0) \\ \text{along } z: & (x,y) = (0,0) \end{array}$$
The block is not held. Find the line. The picture is below.
+++ A hint
We know from above what is left: $\omega_2 = \omega_3 = 0$.
+++ Ours
The line runs in the direction $x$. It has to meet the two rods in the direction $y$, both at the height $z = 0$, and the rod over $(0,0)$ in the direction $z$. So it is the line with $y = 0$, $z = 0$. This is the line of one of the rods! The block can turn about it, for a rod does not notice a turn about its own line.
:::

:::piece door
:::

*These are the six rods.* The arrows show the velocities of this turn. Take one rod away and put another one in its place, until the block is held with six.

There is a second kind of failure. If all points have the same velocity $t \ne 0$, we have a **shift**, $\omega = 0$. A rod allows it exactly if it is perpendicular to $t$. For instance no choice of rods in the directions $x$ and $y$ alone stops the block from going up. This too can be seen. One may think of a shift as a turn about a line that is infinitely far away.

:::answer 1
**When do rods hold a thing still?** For a plate one looks for one point on all lines, or for one direction of all lines. For a block one looks for one line that meets all lines or is parallel to them. Is this the whole answer? If you think so, say why. If not, say what may be missing.
:::

# Not every motion is a turn
@ What does a block do that neither turns nor shifts?

Put these six rods on the block:

$$\begin{array}{ll} \text{along } x: & (y,z) = (0,0),\,(0,1) \\ \text{along } y: & (x,z) = (0,0),\,(1,1) \\ \text{along } z: & (x,y) = (0,1),\,(1,1) \end{array}$$

:::piece hidden
:::

The block is not held. But whoever looks for a line that meets all six rods will look for a long time.

:::try hidden
Solve the six equations. Which motions are left? Does any point stand still in a motion that is left and is not $0$?
+++ A hint
The two rods in the direction $x$ give $\omega_2 = 0$ and $t_1 = 0$.
+++ Ours
The first two say $t_1 = 0$ and $t_1 + \omega_2 = 0$, so $t_1 = \omega_2 = 0$. The next two say $t_2 = 0$ and $t_2 + \omega_3 - \omega_1 = 0$, so $\omega_3 = \omega_1$. The last two say $t_3 + \omega_1 = 0$, and once more $t_3 + \omega_1 - \omega_2 = 0$. So all motions that are left are multiples of
$$\omega = (1, 0, 1), \qquad t = (0, 0, -1) .$$
The velocity at $(x,y,z)$ is $t + \omega \times (x,y,z) = (-y,\; x - z,\; y - 1)$. If the first coordinate is $0$, then $y = 0$, and the last one is $-1$. So no point stands still, and the same holds for every multiple except $0$. And it is no shift, since $\omega \ne 0$.
:::

So there is a third kind of motion. To understand it, look at a motion with $\omega$ pointing straight up to us, and look down on it from above.

:::piece still
:::

*Press a point to see how it moves sideways.* One of the points does not move sideways at all. Find it with as few presses as possible. The block turns to the left, and $\omega$ has the length $1$. The arrows are drawn short, but the numbers are exact.

:::try twopresses
How many presses do you need before you know where the point is? Does it always exist?
+++ A hint
If the point $c$ stands still in this view, how does the arrow at $x$ lie with respect to $x - c$?
+++ Ours
Seen from above, the sideways velocities are those of a plate, and here the turning is not $0$. So there is exactly one still point $c$. If a pressed point has no arrow, it is $c$. Otherwise the arrow at $x$ is perpendicular to $x - c$. So two different points with arrows give two lines, each through its point and perpendicular to its arrow, and $c$ lies on both. If they are not the same line, $c$ is where they cross. If they are the same line, press a point outside it. One press is enough if one also uses the numbers. The length of the velocity is the distance to $c$, because $\omega$ has the length $1$, and $c$ lies to the left of the arrow. With the quarter turn $J$ this is $c = x + J v(x)$, where $v(x)$ is the sideways velocity.
:::

But what we do not see from above is the velocity straight up or down. If $\omega$ is upright, all points have the same upward velocity, since $\omega \times x$ is horizontal. So on the upright line over $c$ the points run along the line, all equally fast. Around it everything turns. This is what a nut does on a bolt.

A **screw** about a line $g$ is the sum of a turn about $g$ and a shift along $g$. We allow that one of the two is missing. If both are there, we call it a **real screw**. A shift is a screw about every line in its direction. For the other motions the axis is determined:

:::law Every motion except 0 is a screw
Let $(\omega, t)$ be a motion with $\omega \ne 0$. There is exactly one line $g$ whose points move along $g$ or stand still. It has the direction $\omega$, and all its points have the velocity $h\omega$ with
$$h = \frac{\omega \cdot t}{\omega \cdot \omega} .$$
So the motion is a turn exactly if $\omega \ne 0$ and $\omega \cdot t = 0$.
:::

:::try screw
Prove the law. Split $t$ into a part along $\omega$ and a part perpendicular to it.
+++ A hint
Look for $c$ with $t + \omega \times c = h\omega$. Which vectors have the form $\omega \times c$?
+++ Another hint
Try $c = \dfrac{\omega \times t}{\omega \cdot \omega}$. For $u$ perpendicular to $\omega$ one has $\omega \times (\omega \times u) = -(\omega \cdot \omega)\,u$.
+++ Ours
Multiply $t + \omega \times c = h\omega$ by $\omega$. The cross product is perpendicular to $\omega$, so $h = \frac{\omega \cdot t}{\omega \cdot \omega}$ is the only possible number. Put $u = t - h\omega$. Then $u \cdot \omega = 0$, and $\omega \times t = \omega \times u$. For $c = \frac{\omega \times t}{\omega \cdot \omega}$ we get
$$\omega \times c = \frac{\omega \times (\omega \times u)}{\omega \cdot \omega} = -u .$$
So the velocity at $c$ is $t - u = h\omega$. The points with this velocity are the solutions of $\omega \times x = -u$, and they are the points $c + s\omega$, a line in the direction $\omega$. Any line whose points move along it or stand still must consist of such points. For let $x$ and $y$ be two points of the line, with the velocities $k\,e$ and $k'e$, where $e$ points along the line. The rule for $x$ and $y$ says $(k - k')\,e \cdot (x - y) = 0$, so $k = k'$. So $\omega \times (x - y) = 0$, the line has the direction $\omega$, and the velocity is a multiple of $\omega$, which must be $h\omega$.

The motion is a turn exactly if the points of $g$ stand still, so if $h = 0$.
:::

The corresponding theorem for whole displacements goes back to Giulio Mozzi, 1763. In Italy [the axis still has his name](https://en.wikipedia.org/wiki/Chasles%27_theorem_%28kinematics%29). If you know [the axis of a system of forces](R:dev.lin.wedge.sums.two-ropes), you have seen the law before: a force and its moment behave like $\omega$ and $t$.

:::try blockaxis
Find the axis and the number $h$ for the motion that the six rods above leave free. Where does the axis run in the block?
+++ Ours
$\omega = (1,0,1)$ and $t = (0,0,-1)$. So $\omega \cdot t = -1$, $\omega \cdot \omega = 2$ and $h = -\frac12$. And $\omega \times t = (0, 1, 0)$, so $c = (0, \frac12, 0)$. The axis runs from the middle of one edge through the middle of the block, $(\frac12, \frac12, \frac12)$, to the middle of the opposite edge. The block turns about this line and slides along it at the same time, against the direction of $\omega$.
:::

:::piece screw
:::

*Move the block along its screw.* The golden line is the axis. The rods allow only the velocity at the beginning. If the block really went on like this, their lengths would change.

Of the $424$ choices of six edges that fail, $412$ allow a turn or a shift. In the other $12$ nothing but a real screw is left. These are the failures that show neither a common line nor a direction perpendicular to all rods. All twelve are the same block, seen from different sides or in a mirror: the axis can join the middles of two opposite edges in six ways, and on each axis the screw can have two senses.

One more thing is different from the turns. The sum of two motions is a motion: add the velocities at each point. But the sum of two turns need not be a turn.

:::try addturns
Add the turn about the axis of $x$ with $\omega = (1,0,0)$, and the turn about the line through $(0,0,1)$ in the direction $y$ with $\omega = (0,1,0)$. What do you get? When is the sum of two turns about the lines $g$ and $g'$ again a turn, when is it a shift, and when a real screw?
+++ A hint
For the sum $(\omega + \omega', t + t')$ calculate $(\omega + \omega') \cdot (t + t')$.
+++ Ours
The first turn has $t = 0$. The second one has $t' = (0,0,1) \times (0,1,0) = (-1, 0, 0)$. The sum is $\omega = (1,1,0)$, $t = (-1,0,0)$ with $\omega \cdot t = -1$. It is a real screw, with $h = -\frac12$.

In general $\omega \cdot t = 0$ and $\omega' \cdot t' = 0$, so
$$(\omega + \omega') \cdot (t + t') = \omega \cdot t' + \omega' \cdot t .$$
This is the expression that says whether $g$ and $g'$ meet. So if the two lines have no common point and are not parallel, the sum is a real screw. If they meet or are parallel, it is a turn for $\omega + \omega' \ne 0$. For $\omega + \omega' = 0$ it is a shift if $t + t' \ne 0$, and otherwise it is $0$: two opposite turns about the same line.
:::

:::found
A motion has six numbers. If $\omega \ne 0$ and $\omega \cdot t = 0$, it is a turn, and the six numbers belong to a line. If $\omega = 0$ and $t \ne 0$, it is a shift. If $\omega \cdot t \ne 0$, it is a real screw, and no point stands still.
:::

# Four rods and two axes
@ What can a block still do on four rods?

Four rods leave at least two independent motions. If the four equations are independent, the motions that are left are the combinations $pA + qB$ of two of them. Are there turns among these? Each of them has a line that meets each of the four rods or is parallel to it.

Take four rods that one can calculate with:

- the first along the axis of $x$,
- the second at the height $1$ above the axis of $y$, so through $(0,0,1)$ in the direction $y$,
- the third upright, through $(1,1,0)$,
- the fourth at the height $\frac12$, on the line $x + y = c$. The number $c$ can be chosen.

:::piece four
:::

*Slide the fourth rod.* The golden lines meet all four rods or are parallel to them. A golden point marks a place where they meet, if it lies in the picture. For $c = 0$ the golden line is parallel to the third rod. Watch how many golden lines there are. The thin lines are the axes of $x$ and $y$.

:::try axisline
A line meets the first rod in $(a, 0, 0)$ and the second one in $(0, b, 1)$. When does it meet the third rod? And when the fourth?
+++ A hint
The points of the line are $((1-s)a,\; sb,\; s)$.
+++ Ours
It meets the third rod if $(1-s)a = 1$ and $sb = 1$ for some $s$. So $a, b \ne 0$, $1 - s = \frac1a$ and $s = \frac1b$, which means
$$\frac1a + \frac1b = 1, \qquad\text{or}\qquad a + b = ab \ \text{ with } a, b \ne 0 .$$
(The numbers $a = b = 0$ also satisfy the last equation. They will get a meaning below.)
At the height $\frac12$ the line has the point $(\frac a2, \frac b2)$. It lies on the fourth rod if $a + b = 2c$.
:::

:::try twoaxes
Find the lines for $c = \frac94$. For which $c$ are there two lines, one, or none?
+++ A hint
You know the sum and the product of $a$ and $b$.
+++ Ours
$a + b = 2c$ and $ab = 2c$. So $a$ and $b$ are the solutions of $r^2 - 2cr + 2c = 0$, that is, $r = c \pm \sqrt{c^2 - 2c}$.

For $c = \frac94$ we get $c^2 - 2c = \frac{81}{16} - \frac{72}{16} = \frac9{16}$, so $r = \frac94 \pm \frac34$. One line goes from $(3,0,0)$ to $(0,\frac32,1)$, and the other one from $(\frac32,0,0)$ to $(0,3,1)$.

There are two lines if $c^2 - 2c > 0$, so for $c > 2$ and for $c < 0$. There is one line for $c = 2$. For $c = 0$ we get $a = b = 0$, the upright line over $0$. It is parallel to the third rod and meets the others, so it counts. Between $0$ and $2$ there is none. (Lines that are parallel to one of the first two rods meet it at infinity only. They do not appear here: such a line would consist of the points $(x,1,1)$ or of the points $(1,y,0)$, and neither meets the fourth rod. A line parallel to the fourth rod is horizontal, and so it cannot meet the first two rods, which have different heights.)
:::

Are the four rods independent? They stand at $(0,0,0)$, $(0,0,1)$, $(1,1,0)$ and $(\frac c2, \frac c2, \frac12)$. The first three equations are $t_1 = 0$, $t_2 = \omega_1$ and $t_3 = \omega_2 - \omega_1$. With them the fourth one becomes
$$\omega_2 - \omega_1 = 2c\,\omega_3 .$$
It says something new for every $c$. So exactly two independent motions are left.

With $c = \frac94$ the block can turn about two lines in space. The two turns are independent, so each other motion that is left is a combination of them. With $c = 1$ the block is not held either, for four rods never hold it. But it can only screw.

Why two? The reason is not hidden in our four rods.

:::law Four rods
Let four rods be independent. Then the motions that they allow are the combinations $pA + qB$ of two independent motions $A$ and $B$. There are three numbers $\alpha$, $\beta$, $\gamma$ such that $pA + qB$ is a turn, a shift or $0$ exactly if
$$\alpha p^2 + \beta pq + \gamma q^2 = 0 .$$
So either every motion except $0$ that is left is a turn or a shift, or there are at most two turns and shifts among them, if one does not count multiples of the same motion twice. In the second case at most two lines meet all four rods or are parallel to them.
:::

:::try quadratic
Find the equation. What are $\alpha$, $\beta$ and $\gamma$ if $A = (\omega, t)$ and $B = (\omega', t')$?
+++ A hint
A motion that is not $0$ is a turn or a shift exactly if the product of its two halves is $0$.
+++ Ours
For $pA + qB$ the product of the two halves is
$$\begin{aligned} (p\omega &+ q\omega') \cdot (pt + qt') \\ &= p^2\,\omega \cdot t + pq\,(\omega \cdot t' + \omega' \cdot t) \\ &\quad + q^2\,\omega' \cdot t' . \end{aligned}$$
It is $0$ exactly for turns, for shifts and for the motion $0$.

Now count the solutions other than $p = q = 0$, up to a common factor, if not all three coefficients are $0$. For $q \ne 0$ divide by $q^2$. Then $r = \frac pq$ satisfies $\alpha r^2 + \beta r + \gamma = 0$. If $\alpha \ne 0$, there are at most two such $r$, and $q = 0$ is no solution. If $\alpha = 0$, then $q = 0$ is one solution, and $\beta r + \gamma = 0$ has at most one more. So there are at most two. If all three coefficients are $0$, every motion except $0$ is a turn or a shift.
:::

[That at most two lines meet four lines in general](R:dev.lin.wedge.four.edges-of-a-cube) is an old theorem of geometry. Here it says what a block can still do. If the equation has only the solution $p = q = 0$, no line meets all four rods. Two independent motions are left all the same, and all their combinations except $0$ are real screws. The other extreme exists too. Let two of the rods run through a point $P$ and let the two others lie in a plane that contains $P$. Then every line of this plane through $P$ meets each of the four rods or is parallel to it. For each vector $u \ne 0$ parallel to the plane, the turn about the line through $P$ in the direction $u$ is $(u,\; P \times u)$. Together with the motion $0$ these pairs form a space of dimension two. If the four rods are independent, no other motions are left. So every motion except $0$ that is left is a turn, and none is a shift.

:::try sense
Let $c = 1$. The motions that are left have
$$\omega = \bigl(p,\; q,\; \tfrac{q-p}{2}\bigr), \qquad t = (0,\; p,\; q - p) .$$
Check this for the four rods. Then show that $h > 0$ for all of them, except for the motion $0$. What does this mean for a block on these four rods?
+++ A hint
The fourth rod passes through $(1, 0, \frac12)$ in the direction $(1, -1, 0)$.
+++ Ours
The velocity at $(x,y,z)$ is $t + \omega \times (x,y,z)$, which is
$$\begin{aligned} \bigl(\;&qz - \tfrac{q-p}2 y,\\ &p + \tfrac{q-p}2 x - pz,\\ &q - p + py - qx\;\bigr) . \end{aligned}$$
On the first rod, $y = z = 0$, the first coordinate is $0$. On the second one, $x = 0$ and $z = 1$, the second coordinate is $p - p = 0$. On the third one, $x = y = 1$, the last coordinate is $q - p + p - q = 0$. At $(1,0,\frac12)$ the first coordinate is $\frac q2$ and the second one is $p + \frac{q-p}2 - \frac p2 = \frac q2$. They are equal, so the product with $(1,-1,0)$ is $0$. The four rods leave no other motions: their equations determine $t_1$, $t_2$, $t_3$ and $\omega_3$ one after the other, as soon as $\omega_1 = p$ and $\omega_2 = q$ are chosen.

$\omega \cdot t = pq + \frac{(q-p)^2}2 = \frac{p^2 + q^2}2$. This is positive unless $p = q = 0$. So $h > 0$. *Whatever the block does, it screws in the same sense*, the sense of an ordinary screw. Seen in a mirror, the four rods would only allow screws of the other sense. For let $Q$ be the reflection in a plane through $0$. It turns the sense of a cross product round, $Q(\omega \times x) = -(Q\omega) \times (Qx)$. So the mirror image of the motion $(\omega, t)$ is $(-Q\omega,\; Qt)$, and its $h$ is $-h$. If the mirror stands elsewhere, the whole picture is moved by some vector $b$ as well. A field $t' + \omega' \times x$ then becomes $t' + \omega' \times (x - b)$. The new term $-\omega' \times b$ is perpendicular to $\omega'$, so $\omega' \cdot t'$ and $h$ stay the same.
:::

:::found
Four independent rods leave two independent motions. One equation of degree two decides how many turns and shifts are among them, up to a factor: none, one, two, or all.
:::

# The sixth rod
@ Where should the last rod go, and where is it wasted?

Five independent rods leave one motion, up to a factor. Then the last rod is easy to judge. It must not allow this motion. If the rod ends at the point $a$ of the block, look at the velocity $v(a)$ of the motion that is left. *The sixth rod is wasted exactly if it stands perpendicular to $v(a)$, or if $v(a) = 0$.*

Suppose that a screw about an upright axis is left, with $h = 1$. Of its multiples we take the one for which $\omega$ has the length $1$ and points up. At the distance $r$ from the axis a point goes sideways with the speed $r$, and up with the speed $1$.

:::piece useless
:::

*Choose a distance from the axis. Then find the slope at which a rod is wasted.* We look horizontally towards the axis, and the point is in front of it, so it goes to the right. The rod lies in the plane of the picture.

:::try slopes
Which slope is wasted at the distance $r$? What are all wasted rods at one point, also those that do not lie in the plane of the picture? What happens for points on the axis, and for points far away?
+++ Ours
In the picture the velocity is $(r, 1)$. A rod with the slope $m$ has the direction $(1, m)$. The product is $r + m$, so the slope $m = -r$ is wasted.

In space all wasted rods at the point $a$ form the plane through $a$ perpendicular to $v(a)$. On the axis this plane is horizontal. The farther away the point is, the steeper the plane becomes. It always contains the direction towards the axis.
:::

So through every point of space there is a whole plane full of wasted lines, one for each direction in the plane. For a turn it is the plane that contains the point and the axis, and on the axis itself every line is wasted. For a real screw, go away from the axis along a horizontal ray. At the beginning the plane is horizontal. Then it turns about the ray, more and more towards the upright, and never gets there.

If the last rod is nearly wasted, the block is held in the sense of our definition. But the equations nearly allow a motion, and a small error in the last rod can make a large difference. Let the first five rods keep their lengths, and let the last one become longer with the speed $e$. If $n$ is the vector of length $1$ along this rod, from the fixed end to $a$, then the block moves with $\frac e{n \cdot v(a)}$ times the motion that the first five leave. Choose the multiple of this motion whose largest speed on the block is $1$. Then the largest speed that results is $\frac{|e|}{|n \cdot v(a)|}$. So a small $n \cdot v(a)$ turns a small error into a large effect. A good sixth rod stands along $v(a)$, at a point where $v(a)$ is long.

## The other side of the same six rows

Until now rods forbade motions. One can also ask what they can carry. A force $F$ that acts at the point $a$ pushes a block and tries to turn it. The turning effect is measured by the vector $a \times F$, the **moment** of the force. If $F \ne 0$, the line through $a$ in the direction $F$ is the line of the force, and the length of the moment is $|F|$ times the distance of this line from $0$. If $F = 0$, the moment is $0$. For a stiff body two sets of forces have the same effect if their sums and the sums of their moments agree. If a rod pushes or pulls the block with the force $f\,d$ at the point $a$, then its effect has six numbers: the force $f\,d$ and its moment $f\,(a \times d)$. These are again the numbers of the rod, times $f$.

A load on the block, whatever it consists of, has a total force $F$ and a total moment $M$. The rods carry it if one can choose numbers $f_1, \dots, f_n$ such that
$$\sum_i f_i\,(d_i,\; a_i \times d_i) = -(F, M) .$$

:::law What rods can carry
Rods hold a block exactly if they can carry every load. If there are exactly six rods, they then carry each load in exactly one way.
:::

:::try carry
Prove this. What does an allowed motion say about the loads that can be carried?
+++ A hint
The table with the rows $(d_i,\; a_i \times d_i)$ has as many independent rows as independent columns.
+++ Ours
The loads that can be carried are the combinations of the rows. They are all of six-dimensional space exactly if there are six independent rows. On the other hand the rods hold the block exactly if the equations have only the solution $0$, so if the rank of the table is six. These are the same condition. If there are exactly six rows and they are independent, each vector is a combination in one way only.

Let the rods allow the motion $(\omega, t)$. Then every row satisfies $d \cdot t + (a \times d) \cdot \omega = 0$. So every load that can be carried satisfies $F \cdot t + M \cdot \omega = 0$. This expression is the power with which the load would drive the motion. *What can still move cannot be supported against a load that pushes it.* And there always is such a load. For if the motion is not $0$, some point $a$ of the block has a velocity $v(a) \ne 0$. Let the single force $F = v(a)$ act there. With $M = a \times F$ we get
$$F \cdot t + M \cdot \omega = F \cdot (t + \omega \times a) = |v(a)|^2 > 0 ,$$
so the rods cannot carry this load.
:::

:::try table
A heavy square board rests on four upright legs, one at each corner, and nothing else touches it. Somebody puts a weight near its middle. Can one calculate how much each leg carries?
+++ A hint
Let the legs push with $f_1, f_2, f_3, f_4$, in order round the table. Find a choice that is not $0$ and has no effect at all.
+++ Ours
No. Let two opposite legs push up with the force $1$, and let the two others pull down with the force $1$. The total force is $0$. The moments cancel too, because the two pairs have the same middle point. So $(1,-1,1,-1)$ has no effect. If $f_1, \dots, f_4$ carry the board with the weight, so do $f_1 + s$, $f_2 - s$, $f_3 + s$, $f_4 - s$. If all four are positive, they stay positive for every small $s$, and all these choices are possible. So the equations do not decide. What really happens depends on how much each leg and the floor give way.

Can all four legs push? Let $p$ be the point of the floor under the common centre of mass of board and weight. If the board is the same everywhere, $p$ is near the middle, as the weight is. If $p = (x, y)$ in a square with the side $1$, then the shares $(1-x)(1-y)$, $x(1-y)$, $xy$, $(1-x)y$ of the total weight carry it, and all are positive if $p$ lies inside the square. For the middle each share is a quarter.

With three legs, not in one line, the forces are determined. An upright leg at $(x_i, y_i)$ has the row $(0,0,1,\; y_i, -x_i, 0)$, and the determinant of the three rows $(1, y_i, -x_i)$ is, up to the sign, twice the area of the triangle. So the three rows are independent, and a load that pushes straight down is a combination of them in one way only. When does no leg have to pull? Let $c_1, c_2, c_3$ be the feet and $p$ the point under the common centre of mass. Divide the three equations by the total weight, and call the shares $\lambda_i$. They say $\sum \lambda_i = 1$ and $\sum \lambda_i c_i = p$. So shares that are all at least $0$ exist exactly if $p$ lies in the triangle, edges included. For the part that the added weight alone causes, put its own place for $p$. For the square the same shows that three of the four rows are independent, so there is no other choice without effect than the multiples of $(1,-1,1,-1)$.
:::

Exactly six, no more and no less, is a rule of people who build measuring instruments. William Thomson, who became Lord Kelvin, and James Clerk Maxwell described [supports with six points of contact](https://en.wikipedia.org/wiki/Kinematic_coupling) around 1870. One can take the instrument off and put it back, and it stands in the same place.

:::answer 2
**When do rods hold a thing still?** You now know turns, shifts and screws, and what rods can carry. Say again what six rods must not do. Can one *see* it?
:::

# The platform
@ In which position does a flight simulator become loose?

A cabin stands on a platform. Six rods carry it, and a motor can change the length of each rod. Eric Gough used [such an arrangement of six rods](https://en.wikipedia.org/wiki/Stewart_platform) in 1954 to test tyres, and later flight simulators were built in this way. As long as the rods hold the platform, the motors control how it moves. In a position in which the rods do not hold it, the platform is loose, however strong the motors are.

Take the simplest form. The base is a triangle $A_1A_2A_3$ on the floor, the platform is a triangle $B_1B_2B_3$ above it. From $B_1$ two rods go to $A_2$ and $A_3$, from $B_2$ to $A_3$ and $A_1$, and from $B_3$ to $A_1$ and $A_2$.

:::piece platform
:::

*Turn the platform and look for the position in which it is loose.* The second picture shows it from above. Two rods end at each corner of the platform, and they lie in a plane. Choose a corner to see this plane. The golden line shows where it cuts the plane of the platform.

A determinant with six rows would answer the question. But the rods come in pairs, and this makes it easier.

:::try corner
The platform begins to move. What do the two rods at $B_1$ say about the velocity of $B_1$?
+++ Ours
It is perpendicular to both rods. If $B_1$, $A_2$, $A_3$ do not lie in one line, the two rods span the plane $E_1$ through these three points, and the velocity of $B_1$ is a multiple $c_1 n_1$ of a normal vector $n_1$ of $E_1$.
:::

In the same way $B_2$ has a plane $E_2$ with a normal vector $n_2$, and $B_3$ has a plane $E_3$ with a normal vector $n_3$.

So six equations have become one number for each corner. Now $c_1, c_2, c_3$ must fit together, because the platform is stiff.

:::try threepoints
Let $B_1, B_2, B_3$ not lie in one line, and let $v_1, v_2, v_3$ be vectors with $(v_i - v_j) \cdot (B_i - B_j) = 0$ for each pair. Show that there is exactly one motion $(\omega, t)$ that gives $B_i$ the velocity $v_i$.
+++ A hint
Compare dimensions. Without the three conditions, all triples $(v_1, v_2, v_3)$ of vectors form a space of dimension $9$.
+++ Another hint
Why can a motion give all three corners the velocity $0$ only if it is $0$? Why are the three conditions independent?
+++ Ours
If a motion gives the three corners velocity $0$, then $\omega \times (B_1 - B_2) = 0$ and $\omega \times (B_1 - B_3) = 0$. The two differences are not parallel, so $\omega = 0$, and then $t = 0$. So different motions give different triples, and the triples that come from motions form a space of dimension $6$.

They satisfy the three conditions. Are these independent? Suppose that a combination with the numbers $\lambda_{12}, \lambda_{13}, \lambda_{23}$ is $0$ for all triples. Choose $v_2 = v_3 = 0$ and $v_1$ in any way. Then $v_1 \cdot (\lambda_{12}(B_1 - B_2) + \lambda_{13}(B_1 - B_3)) = 0$ for every $v_1$. As the two differences are independent, $\lambda_{12} = \lambda_{13} = 0$. In the same way $\lambda_{23} = 0$. So the triples with the three conditions form a space of dimension $9 - 3 = 6$. It contains the other one, so they are equal.
:::

Let $E_{ij} = n_i \cdot (B_j - B_i)$. This number is $0$ exactly if the corner $B_j$ lies in the plane $E_i$, and its sign says on which side of the plane $B_j$ lies.

:::try fit
Show that the platform is loose exactly if there are $c_1, c_2, c_3$, not all $0$, with
$$\begin{aligned} c_1E_{12} + c_2E_{21} &= 0 , \\ c_2E_{23} + c_3E_{32} &= 0 , \\ c_3E_{31} + c_1E_{13} &= 0 , \end{aligned}$$
and that this is so exactly if
$$E_{12}E_{23}E_{31} + E_{13}E_{32}E_{21} = 0 .$$
+++ A hint
Put $v_i = c_in_i$ into the condition for $B_1$ and $B_2$. What is $n_1 \cdot (B_1 - B_2)$?
+++ Ours
$n_1 \cdot (B_1 - B_2) = -E_{12}$ and $n_2 \cdot (B_1 - B_2) = E_{21}$. So the condition for $v_1 = c_1n_1$ and $v_2 = c_2n_2$ says $-c_1E_{12} - c_2E_{21} = 0$. The two others go in the same way. By what we have just shown, solutions belong to motions, and the motion is $0$ only if all $c_i$ are $0$, because $n_i \ne 0$.

The three equations have a solution that is not $0$ exactly if their determinant is $0$. In the order $c_1, c_2, c_3$ the rows are $(E_{12}, E_{21}, 0)$, $(0, E_{23}, E_{32})$ and $(E_{13}, 0, E_{31})$. The determinant is $E_{12}E_{23}E_{31} + E_{21}E_{32}E_{13}$.
:::

So far this is a calculation. But look at this sum of two products. It appears in another place too. The planes $E_1$, $E_2$, $E_3$ cut the plane of the platform, in general in the three lines that you saw from above. When do they run through one point?

:::try meetintop
Each point of the platform's plane is $b_1B_1 + b_2B_2 + b_3B_3$ with $b_1 + b_2 + b_3 = 1$. Write down what it means that this point lies on all three planes. What is the determinant?
+++ A hint
For $x = b_1B_1 + b_2B_2 + b_3B_3$ one has $n_1 \cdot (x - B_1) = b_2E_{12} + b_3E_{13}$.
+++ Ours
The conditions are
$$\begin{aligned} b_2E_{12} + b_3E_{13} &= 0 , \\ b_1E_{21} + b_3E_{23} &= 0 , \\ b_1E_{31} + b_2E_{32} &= 0 . \end{aligned}$$
They have a solution that is not $0$ exactly if
$$\det\begin{pmatrix} 0 & E_{12} & E_{13} \\ E_{21} & 0 & E_{23} \\ E_{31} & E_{32} & 0 \end{pmatrix} = 0 ,$$
and this determinant is $E_{12}E_{23}E_{31} + E_{13}E_{21}E_{32}$. *It is the same expression.* Two different tables have the same determinant.

If the solution has $b_1 + b_2 + b_3 \ne 0$, divide by this sum, and we have a common point. If the sum is $0$, then $b_1B_1 + b_2B_2 + b_3B_3$ is a direction in the plane of the platform, and it is not $0$. The equations say that it is parallel to all three planes. So the three planes and the plane of the platform have a common direction, that is, a common point at infinity.

Conversely a common point gives numbers $b_i$ with the sum $1$, so a solution that is not $0$. And let $u \ne 0$ be a common direction. It is parallel to the plane of the platform, so $u = b_2(B_2 - B_1) + b_3(B_3 - B_1)$. Put $b_1 = -b_2 - b_3$. Then $u = b_1B_1 + b_2B_2 + b_3B_3$, and the left sides of the three equations are $n_1 \cdot u$, $n_2 \cdot u$ and $n_3 \cdot u$. They are $0$, and the $b_i$ are not all $0$.
:::

:::law The platform
Let the corners of the platform not lie in one line, and let no $B_i$ lie on the line of the two corners of the base to which its rods go. The six rods do *not* hold the platform exactly if the planes $E_1$, $E_2$, $E_3$ and the plane of the platform have a common point or a common direction.
:::

One can see this without a determinant: *prolong the three planes that contain a pair of rods, and look where they cut the plane of the platform.*

:::try quarter
Now let both triangles be equilateral and horizontal, with their centres on one upright line. Seen from above, let $B_1, B_2, B_3$ follow each other in the same sense as $A_1, A_2, A_3$. In the **usual position**, the one at the beginning of the piece, each $B_i$ stands, seen from above, exactly opposite to $A_i$: the arrow from the centre $T$ of the platform to $B_i$ points against the arrow from the centre of the base to $A_i$. By which angles must one turn the platform to make it loose? Does it matter how high it stands or how large it is?
+++ A hint
By symmetry the three lines in the plane of the platform go over into each other by a third of a turn. When do they run through one point?
+++ Another hint
Which direction has the line in which $E_1$ cuts the plane of the platform? The plane $E_1$ contains the edge $A_2A_3$ of the base.
+++ Ours
A third of a turn about the upright line carries the three lines into each other. If they had a common point outside the axis, its image would also be a common point, and two different lines have only one. The three lines have three different directions, so they are different. So they have a common point exactly if they run through the centre $T$ of the platform. For three different directions there is no common direction either.

$E_1$ cuts the floor in the line $A_2A_3$ and the horizontal plane of the platform in a parallel line through $B_1$. It runs through $T$ exactly if $TB_1$ is parallel to $A_2A_3$.

In the usual position $TB_1$ has the direction of the line from $A_1$ through the centre of the base, so it is perpendicular to the edge $A_2A_3$. So the platform is loose exactly after *a quarter of a turn* from the usual position, to the left or to the right. The height and the size do not matter.

The sense was important. If $B_1, B_2, B_3$ follow each other in the opposite sense, the three lines always have a common point, and the platform is loose in every position. Here is why. Let $u_1,u_2,u_3$ be the unit vectors from the centre of the base to $A_1,A_2,A_3$, seen from above, at the angles $\alpha_1,\alpha_2,\alpha_3$. The line number $i$ runs through $B_i$ perpendicular to $u_i$. Seen from $T$, it consists of the $x$ with $x\cdot u_i=B_i\cdot u_i$. In the opposite sense $B_i$ stands at an angle $\theta-\alpha_i$, with one $\theta$ for all three, and at the same distance $r$ from $T$. So $B_i\cdot u_i=r\cos(\theta-2\alpha_i)$. The angles $2\alpha_i$ differ by thirds of a turn as the $\alpha_i$ do, so these three numbers have the sum $0$. The three $u_i$ have the sum $0$ too. So a point on two of the lines lies on the third.
:::

Turn the piece to $90$ degrees and look at it once more. The arrows show one motion that the six equations allow: the platform turns to the right and rises. With the opposite sign it turns to the left and sinks. In this instant no length changes. (With these six lengths there is still no second position near this one. We shall see why, when the same happens to a plate.) One can calculate the motion. Let the base have the radius $s$ and the platform the radius $r$ and the height $h$, and let $u_i$ be the horizontal vector of length $1$ from the centre of the base to $A_i$. After the quarter turn to the left $B_i$ stands at $-r\,Ju_i$ in the height $h$, where $J$ is the quarter turn. If the platform turns to the left with the speed $1$, $B_i$ gets the velocity $r u_i$. Add a sinking with the speed $\frac{rs}{2h}$. For a rod from $A_j$ to $B_i$ with $j \ne i$ we have $u_i \cdot u_j = -\frac12$. So the product of the velocity with the rod is $\frac{rs}2 - \frac{rs}{2h}\,h = 0$. If it turns to the right, it rises. Compared with the usual position, three rods have become long and three short, as after any smaller turn. No rod looks wrong. Only the three planes give a warning. And since the height does not matter, no engineer can escape by building the platform higher.

# Does it really hold?
@ What does the first instant say about what comes later?

We have looked at velocities in one instant. If all of them are forbidden, is the block really fixed? It might creep away so slowly that its velocity is $0$ in the first instant.

:::law Held is held
If rods hold a block, then the block has no other position near this one in which all rods have the same lengths.
:::

The usual proof uses calculus with six variables. There is another one, with a trick: *take the middle.* Suppose that the block had a second position. The point $a$ of the block goes to $a'$. Let $m = \frac{a + a'}2$ be the middle and $u = a' - a$ the difference.

:::try middle
A rod goes from the fixed point $b$ to $a$, and after the change it goes to $a'$ and has the same length. Show that $u$ is perpendicular to $m - b$. Then take two points $a_1$, $a_2$ of the block and show that $(u_1 - u_2) \cdot (m_1 - m_2) = 0$.
+++ A hint
$|p|^2 - |q|^2 = (p - q) \cdot (p + q)$.
+++ Ours
$0 = |a' - b|^2 - |a - b|^2 = (a' - a) \cdot (a' + a - 2b) = 2\,u \cdot (m - b)$.

For two points the distance stays the same, so
$$\begin{aligned} 0 &= |a_1' - a_2'|^2 - |a_1 - a_2|^2 \\ &= 2\,(u_1 - u_2) \cdot (m_1 - m_2) . \end{aligned}$$
:::

These are exactly the two rules for velocities! No approximation was made. Let $a' = Ra + s$ with a rotation $R$ and a vector $s$. Then the middle of $a$ and $a'$ is $\frac{I + R}2\,a + \frac s2$, where $I$ is the map that changes nothing. If the second position is near enough to the first one, $R$ is close to $I$, so the determinant of $\frac{I+R}2$ is close to $1$ and not $0$. So different points have different middles. Then the middle points form a block that lies between the two positions, slightly squeezed, and in this middle block the *differences* $u$ behave as velocities. (After a half turn it would be otherwise: all points of a line perpendicular to the axis have the same middle.)

:::try finish
Finish the proof. Suppose that there were such second positions as near as one likes to the first one.
+++ A hint
Let six of the rods be independent. Look at the determinant for the six lines through $b_i$ and $m_i$.
+++ Another hint
What happens to this determinant if the second position comes closer and closer to the first one?
+++ Ours
Choose six independent rods. For a second position that is near enough to the first one, four points of the block that are not in one plane have middle points that are not in one plane either. We may use them in the proof about velocities instead of $0, e_1, e_2, e_3$. So there are $\omega$ and $t$ with $u = t + \omega \times m$ for all middle points $m$. They are not both $0$, since the second position is different. By the first rule this motion is allowed by the six rods from $b_i$ to $m_i$. So the determinant of their six rows $(m_i - b_i,\; m_i \times (m_i - b_i))$ is $0$.

Now let the second positions come closer and closer. Then each $m_i$ tends to $a_i$, and the determinant tends to the one for the original rods. All these determinants are $0$, so the original one is $0$. But the original rods are independent. This is a contradiction.
:::

(Why may one use four other points $p_0, p_1, p_2, p_3$ in the proof about velocities? Let $w(x) = u(p_0 + x) - u(p_0)$. The rule gives $w(x) \cdot y = -w(y) \cdot x$ for the three vectors $p_i - p_0$, and they are a basis. Let $L$ be the linear map with these three values. Both sides of $Lx \cdot y = -Ly \cdot x$ are linear in $x$ and in $y$, so this holds for all $x$ and $y$, and in particular for $e_1, e_2, e_3$. So the table of $L$ in the usual coordinates changes its sign when it is turned over, and $L$ is $x \mapsto \omega \times x$. Every further point is determined by its products with the basis, as before.)

## The other direction is false

Suppose that the rods allow a velocity. Must the thing be able to move? Look at the plate again, with three rods that all point to its middle.

:::try orderly
Take three rays from the middle of the plate, $120$ degrees apart. On each of them lies a pin at the distance $r$ from the middle and an outer end at the distance $s$, with $0 < r < s$. The rods allow a turn about the middle. Show that the plate has no other position with the same lengths, neither near nor far.
+++ A hint
Let the plate turn by the angle $\theta$ and shift by $t$. Add up the *squares* of the three lengths.
+++ Another hint
The three pins have the sum $0$, and so have the three outer ends.
+++ Ours
Let $a_1, a_2, a_3$ be the pins and $b_1, b_2, b_3$ the outer ends, seen from the middle. Then $a_1 + a_2 + a_3 = 0$ and $b_1 + b_2 + b_3 = 0$. Let $Ra_i$ be the turned pins. The sum of the squares of the lengths is
$$\begin{aligned} &\sum |t + Ra_i - b_i|^2 \\ &\quad= 3|t|^2 + \sum |Ra_i - b_i|^2 , \end{aligned}$$
because the mixed terms are $2t \cdot \sum (Ra_i - b_i) = 0$. In the triangle of the middle, $Ra_i$ and $b_i$ the angle at the middle is $\theta$, so $|Ra_i - b_i|^2 = r^2 + s^2 - 2rs\cos\theta$. The whole sum is
$$3|t|^2 + 3(r^2 + s^2 - 2rs\cos\theta) .$$
At the beginning it is $3(s-r)^2$. It is larger as soon as $t \ne 0$ or $\cos\theta < 1$. So there is no other position with the same lengths.
:::

The platform after the quarter turn is of the same kind. Let $B_i$ go to $B_i + \delta_i$, with all six rods as long as before. For the two rods at $B_i$, from $A_j$ and $A_k$, this says
$$2\,\delta_i \cdot (B_i - A_j) + |\delta_i|^2 = 0 ,$$
and the same with $A_k$. Subtract: $\delta_i \cdot (A_j - A_k) = 0$. Here $u_i$ is again, as for the platform, the horizontal vector of length $1$ from the centre of the base to $A_i$, and not a displacement. The edge $A_jA_k$ is perpendicular to $u_i$, so it has the direction of $Ju_i$ or the opposite one. So $\delta_i \cdot Ju_i = 0$. The sides of the platform keep their lengths too. Add the changes of their three squares:
$$\begin{aligned} 0 &= 2\sum_{i<j} (B_i - B_j) \cdot (\delta_i - \delta_j) \\ &\quad + \sum_{i<j} |\delta_i - \delta_j|^2 . \end{aligned}$$
As before, $B_i$ stands at $-r\,Ju_i$ in the height $h$, where $r$ is the radius of the platform. As the $Ju_i$ have the sum $0$, the first sum is $-3r\sum_i Ju_i \cdot \delta_i = 0$. So all $\delta_i$ are the same vector $\delta$. It is perpendicular to all $Ju_i$, so it is upright, and the first equation leaves only $\delta = 0$ or a shift down by $2h$. The second is the mirror image below the floor, and far away.

So the plate with the three rods to its middle is *not* held in our sense, and it cannot move at all. Is our definition too strict, then? Build the plate, with rods that are not quite perfect.

:::piece play
:::

*Give the rods a little play*, that is, let each of them become a little longer. Both plates have a radius of $10$ centimetres and rods of $10$ centimetres. The rods of the left plate point to the middle. Those of the right plate run along its rim.

:::try playsize
Let each rod of the left plate become longer by at most $\varepsilon$. Show that the plate can turn by an angle of about $\sqrt{\frac{2(s-r)\,\varepsilon}{rs}}$. What is this for $r = 10$ cm, $s = 20$ cm and $\varepsilon = 0.1$ mm? Compare it with the right plate.
+++ A hint
For small angles $\cos\theta$ is about $1 - \frac{\theta^2}2$.
+++ Ours
First let the plate turn by $\theta$ without a shift. The square of each length is then $(s-r)^2 + 2rs(1 - \cos\theta)$, about $(s-r)^2 + rs\,\theta^2$. It may be at most $(s - r + \varepsilon)^2$, about $(s-r)^2 + 2(s-r)\varepsilon$. So $\theta^2$ is about $\frac{2(s-r)\varepsilon}{rs}$. With the numbers $\frac{2 \cdot 10 \cdot 0.01}{200} = 0.001$, so $\theta$ is about $0.032$, or $1.8$ degrees. The pins move by $3$ millimetres, thirty times the play.

A shift does not help to turn farther. Add up the squares as before: if each length is at most $s - r + \varepsilon$, then
$$\begin{aligned} |t|^2 &+ 2rs(1 - \cos\theta) \\ &\le 2(s-r)\varepsilon + \varepsilon^2 , \end{aligned}$$
and the angle is largest for $t = 0$.

On the right plate a rod of the length $l$ goes from the pin to the left along the rim. After a turn by $\theta$ to the left the square of its length is
$$l^2 + 2r^2(1 - \cos\theta) - 2rl\sin\theta .$$
For a small $\theta$ the length is about $l - r\theta$. So the rods become longer if the plate turns to the right, by about $r|\theta|$. With this $|\theta|$ is about $\frac{0.01}{10} = 0.001$, or $0.06$ degrees.
:::

*That is what the first instant knows.* If a thing is held in our sense, small errors have small effects near its place, at most in proportion to the error. The middle points show it. Let the rod number $i$ of the length $L_i$ become longer by $e_i$, which may be negative, and let the thing go to a position near the first one. Then $u_i \cdot (m_i - b_i) = L_i e_i + \frac{e_i^2}2$ instead of $0$. For a block choose six independent rods. Here $u = t + \omega \times m$, and the rows are $(m_i - b_i,\; m_i \times (m_i - b_i))$. For a plate choose three. There $u = t + \omega Jm$ with a number $\omega$, and the rows for $(t, \omega)$ are $(m_i - b_i,\; Jm_i \cdot (m_i - b_i))$. Near the first position these rows are nearly the original ones. So they are still independent, and the inverse of their table stays bounded. So $\omega$ and $t$ are at most a constant times the largest $|e_i|$. The thing is bounded, so its middle points stay in a bounded region, and all displacements $u$ of its points are at most a constant times the largest $|e_i|$ as well. If the thing is not held, an error of the size $\varepsilon$ may have an effect of the size $\sqrt\varepsilon$, which is much larger, or the thing really moves. Three parallel rods of the same length that go away to the same side are an example of the last case: the plate swings on them like a seat, and all lengths stay the same.

## Four problems

:::try balls
**Three balls.** An instrument stands on three balls that are fixed to it, with the middle points $P_1, P_2, P_3$, not in one line. The first ball lies in a hollow and touches it in three points. The second one lies in a straight groove and touches it in two points. The third one lies on a flat plate and touches it in one point. Each contact works like a rod that goes from the point of contact to the middle of the ball. The three rods at $P_1$ do not lie in one plane, and the two rods at $P_2$ are perpendicular to the groove and not parallel. The groove points towards $P_1$. When is the instrument held?
+++ A hint
What is the velocity of $P_1$? What directions can the velocity of $P_2$ have?
+++ Ours
The velocity of $P_1$ is perpendicular to three independent vectors, so it is $0$. So $P_2$ has a velocity perpendicular to $P_2 - P_1$, by the rule for stiff bodies. It is also perpendicular to the two rods, so it points along the groove, which has the direction $P_2 - P_1$. So it is $0$. What is left are the turns about the line $P_1P_2$. In such a turn $P_3$ moves perpendicular to the plane of $P_1, P_2, P_3$. The last rod forbids this exactly if it does not lie in this plane. So the instrument is held exactly if the flat plate is not perpendicular to the plane of the three points. If the three middle points are at the same height and the flat plate is horizontal, it is held.
:::

:::try nine
**Nine of twelve.** Show that rods along any nine edges of a cube hold it. Are eight always enough?
+++ A hint
How many edges can run in one direction? In how many directions must there be at least three rods?
+++ Ours
In each direction there are four edges. If only one direction had three rods or more, there would be at most $4 + 2 + 2 = 8$. So two directions have at least three rods, say $x$ and $y$. As we saw, three rods in the direction $x$ give $t_1 = \omega_2 = \omega_3 = 0$. In the same way three rods in the direction $y$ give $t_2 = \omega_1 = \omega_3 = 0$. And at most eight rods have the directions $x$ and $y$. So there is one in the direction $z$, and with $\omega = 0$ it says $t_3 = 0$.

Eight are not always enough: all rods in the directions $x$ and $y$ allow a shift in the direction $z$.
:::

:::try round
**All alike.** Somebody sets up a round table. The first rod is chosen in any way. The others come from it by turning it about the upright line through the middle of the table, by $60$, $120$, $180$, $240$ and $300$ degrees. Can these six rods hold the table? Would twelve rods of this kind do it, by $30$ degrees each?
+++ A hint
Look only at screws about the upright line. What does each rod say about them?
+++ Ours
Never, whatever the number of rods is. A screw about the upright line has two free numbers, the speed $\omega$ of the turning and the speed $t$ of the lift. Such a motion looks the same after a turn about the line. So if the first rod allows it, all others allow it. And the first rod says only one linear equation for the two numbers $\omega$ and $t$. It has a solution that is not $0$.

One has to use rods of at least two kinds, as the platform does. Three of its rods come from one by turning, those from $B_1$ to $A_2$, from $B_2$ to $A_3$ and from $B_3$ to $A_1$, and the three others come from another one.
:::

:::try planes
**Two walls.** All rods that hold a block shall lie in two planes. Is this possible? And in three planes?
+++ Ours
Not in two planes. If the planes cross in a line $g$, each rod meets $g$ or is parallel to it, and the block can turn about $g$. If the planes are parallel, all rods allow a shift perpendicular to them.

Three planes can be enough. For the cube take
$$\begin{array}{ll} \text{along } x: & (y,z) = (0,0),\,(1,0) \\ \text{along } y: & (x,z) = (0,0),\,(0,1) \\ \text{along } z: & (x,y) = (0,0),\,(1,0) \end{array}$$
The first two lie in the plane $z = 0$, the next two in $x = 0$, the last two in $y = 0$. The equations are $t_1 = 0$ and $\omega_3 = 0$, then $t_2 = 0$ and $\omega_1 = 0$, then $t_3 = 0$ and $\omega_2 = 0$. So the block is held.
:::

## Still open

Instead of one block one may take many, joined to each other by rods. Then one would like to know whether they hold each other, without knowing the exact positions, if these are chosen without special accidents. For each new block one needs six rods. But they must also be distributed well.

For blocks this is solved. Tiong-Seng Tay proved in 1984: blocks that are joined by rods can hold each other exactly if the rods can be divided so that they contain six separate networks, each of which connects all blocks without a closed loop. (Here one may choose the points at which the rods are fixed, and a block may still move together with all others.) The number six is ours.

For rods that are joined to each other at their ends, as in a crane, it is different. In the plane, if the joints stand without special accidents, [a count of rods and joints decides](A:geo.rigidity.laman). For $n \ge 2$ joints one has to find $2n - 3$ among the rods such that never more than $2k - 3$ of them run between the same $k$ joints, for each $k \ge 2$. In space [the corresponding count is not enough](A:geo.rigidity.false-spatial-count), and in 2024 [no rule was known](https://arxiv.org/abs/2410.00317) that decides it from the pattern in the same way.

:::answer 3
**When do rods hold a thing still?** Answer for somebody who has a block, a box of rods and no computer. What should they look for, and what should they not trust?
:::

:::ours
A block has six ways to move, and each rod takes away at most one. So one needs six. They hold the block exactly if no motion except $0$ escapes all of them, and a motion escapes a rod if the rod stands perpendicular to the velocity at its pin, or if the pin does not move.

What can escape? If some line meets the line of each rod or is parallel to it, the block can turn about it. If all rods are perpendicular to one direction, it can be shifted. This one can see. But there is a third way, the screw, and it needs no such line. Then one has to calculate, or to find a better picture, as for the platform, where four planes with a common point or a common direction betray the danger.

A turn, a rod and a force that is not $0$ are written with the same six numbers, because each of them has a line. This is why one table answers two questions: what can still move, and what can be carried.

And one should not trust order. Three rods that all point to the middle, six rods that are all alike, a platform after a quarter turn look well made, and none of these things is held.
:::
