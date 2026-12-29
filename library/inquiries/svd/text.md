title: Quick here, strong there
question: What does a linear map do to the unit sphere?
design: svd
needs: vectors and matrices, lengths and right angles, complex numbers in the plane
colour: #274c43
form: chapters

# The arm
@ In which directions can you move your hand quickly, and in which are you strong?

Stretch out your arm and push against a wall. You are strong. Now try, with your arm stretched, to move your hand quickly *towards* the wall and back. This does not work at all: you would have to bend your elbow first. But up and down, or left and right, the hand flies, and there you can hardly carry a full bucket.

It is the same with a robot. Its arm has two parts, a shoulder and an elbow, and in each joint there is a motor. The upper arm has the length $\sqrt2$ and the forearm the length $1$. The motors turn with the speeds $p$ and $q$, and they share one supply of power, so that $p^2 + q^2 \leq 1$.

:::piece arm
:::

*Move the elbow with the slider.* The coloured figure shows how quickly the hand can move, in each direction. If the supply is used in all possible ways, the hand gets all velocities in this figure. Can you find a position in which the hand is equally quick in all directions? And one in which there is a direction in which it cannot move?

:::try hand
Let $h$ be the arrow from the shoulder to the hand, and $f$ the arrow from the elbow to the hand. Which velocity has the hand if only the shoulder turns with the speed $1$? Which if only the elbow does? And if both turn, with the speeds $p$ and $q$?
+++ A hint
Something that is turned round a point moves perpendicularly to the arrow from this point.
+++ Ours
If only the shoulder turns, the hand moves on a circle round the shoulder. Its velocity is $h$ turned by a right angle. We call it $h^\perp$. If only the elbow turns, the velocity is $f^\perp$. If both turn, the two are added:
$$v = p\,h^\perp + q\,f^\perp .$$
So the velocity of the hand depends *linearly* on $(p, q)$. The arm itself is a complicated thing with angles. But in each single position its small movements are described by a table with four numbers.
:::

:::try round
In which position is the hand equally quick in all directions? Find the angle at the elbow.
+++ A hint
This is so if $h^\perp$ and $f^\perp$ are perpendicular and equally long. Look at the triangle of shoulder, elbow and hand.
+++ Ours
If $h^\perp$ and $f^\perp$ have the same length $r$ and are perpendicular, then $|v|^2 = r^2(p^2 + q^2)$, and the figure is a circle. This is so exactly if $h$ and $f$ are perpendicular and equally long. As $f$ has the length $1$, the triangle must have a right angle at the hand and two sides of length $1$. The third side then has the length $\sqrt2$, and this is just the length of the upper arm. So there is such a position: the angle at the elbow between the two parts is $45°$.

And in no other position is the figure a circle. For if $|p\,h^\perp + q\,f^\perp|$ is the same for all $(p, q)$ of length $1$, then for $(1, 0)$ and $(0, 1)$ the lengths of $h$ and $f$ are equal, and for $(1, 1)/\sqrt2$ and $(1,-1)/\sqrt2$ it follows that $h \cdot f = 0$.
:::

:::try stuck
In which positions is there a direction in which the hand cannot move? How large is the area of the figure in general?
+++ Ours
The possible velocities are the image of the disc $p^2 + q^2 \leq 1$. A linear map multiplies all areas by the area of the parallelogram of the two image arrows. That is the parallelogram of $h$ and $f$, turned. It has the same area as the one of the upper arm and the forearm, since $h$ is the sum of the two. If $\beta$ is the angle at the elbow, the area is $\sqrt2\,\sin\beta$. So the figure has the area $\sqrt2\,\pi\sin\beta$.

It is zero exactly if the arm is stretched, $\beta = 180°$, or folded completely, $\beta = 0°$. Then the figure is only a segment. The hand can move only perpendicularly to the arm.
:::

The figure looks like an ellipse in every position. Is it really one? And what do its long and its short axis have to do with being strong?

:::answer 0
A first answer, however rough. **What does a linear map do to the ball of all vectors of length at most one?** Say what you suspect, for the plane, for space and for a table with a hundred rows.
:::

# Two wheels
@ Is it always an ellipse?

Take a wheel that turns to the left, and fix a second wheel to its rim, whose arm turns to the right with the same speed. A pen is at the end. What does it draw?

:::piece wheels
:::

*Change the two arms and the position in which the second one begins.* The dotted figure is the goal. Try to hit it exactly.

This toy contains *all* linear maps of the plane. To see this we write points of the plane as complex numbers $z = x + iy$. Remember that $\bar z = x - iy$, and that multiplying by a number of length $1$ is a turn.

:::try twowheels
Let $A$ be any linear map of the plane, with real numbers. Show that there is exactly one pair of complex numbers $p$, $q$ with $A(z) = pz + q\bar z$ for all $z$.
+++ A hint
A linear map is determined by $A(1)$ and $A(i)$.
+++ Ours
The map $z \mapsto pz + q\bar z$ is linear for real numbers. It agrees with $A$ exactly if it does so for $z = 1$ and $z = i$:
$$p + q = A(1), \qquad ip - iq = A(i) .$$
The second equation says $p - q = -iA(i)$. So $p = \frac12(A(1) - iA(i))$ and $q = \frac12(A(1) + iA(i))$, and nothing else is possible.
:::

If $z = e^{it}$ runs once round the unit circle, then $pe^{it}$ runs round a circle of radius $|p|$ to the left, and $qe^{-it}$ round one of radius $|q|$ to the right. The sum is the pen.

:::try halfaxes
Show that the image of the unit circle is an ellipse, possibly flat, and calculate its half axes from $p$ and $q$. Which points of the unit circle go to the ends of the axes?
+++ A hint
When do the two arms point in the same direction? What happens after a quarter of a turn from there?
+++ Ours
Let $p, q \neq 0$, and write $p = |p|e^{i\alpha}$ and $q = |q|e^{i\beta}$. The arms have the same direction if $\alpha + t = \beta - t$, that is at the time $t_0 = \frac{\beta - \alpha}2$. Both then point in the direction $\gamma = \frac{\alpha + \beta}2$. Let $s$ be the time after this moment. Then the pen is at
$$e^{i\gamma}\bigl(|p|e^{is} + |q|e^{-is}\bigr) = e^{i\gamma}\Bigl((|p| + |q|)\cos s + i\,(|p| - |q|)\sin s\Bigr) .$$
This is an ellipse, turned by $\gamma$, with the half axes $|p| + |q|$ and $\bigl||p| - |q|\bigr|$. It is flat if $|p| = |q|$. The ends of the long axis belong to $s = 0$ and $s = \pi$, those of the short one to $s = \frac\pi2$ and $\frac{3\pi}2$. If $p$ or $q$ is $0$, the image is a circle or a point.
:::

So before the map there is a cross of two perpendicular directions, at the times $t_0$ and $t_0 + \frac\pi2$, and it goes to a cross again. This is true in all dimensions.

:::law A cross that remains a cross
Let $A$ be a real table with $m \geq 1$ rows and $n \geq 1$ columns. There are perpendicular vectors $v_1, \dots, v_n$ of length one whose images are perpendicular to each other. Let $s_1 \geq s_2 \geq \cdots$ be the lengths of these images, in falling order. The image of the unit ball is an ellipsoid with those $s_i$ that are not $0$ as half axes, and the numbers $s_i$ depend only on $A$.
:::

[That there is such a cross](A:lin.svd.existence) one sees by looking for the longest image. [That the numbers are determined](A:lin.svd.uniqueness) can be seen at the ellipsoid: it does not know how it has been made. The $s_i$ are called the *singular values*. In what follows $u_i$ is the direction of $Av_i$, so $Av_i = s_iu_i$ with $|u_i| = 1$.

:::try entries
Let $A = \begin{pmatrix} a & b\\ c & d\end{pmatrix}$ be a real table. Show that
$$(s_1 + s_2)^2 = S + 2|D|, \qquad (s_1 - s_2)^2 = S - 2|D|$$
with $S = a^2 + b^2 + c^2 + d^2$ and $D = ad - bc$.
+++ A hint
How are $S$ and $D$ connected with $p$ and $q$?
+++ Ours
With $A(1) = a + ic$ and $A(i) = b + id$ we have $p = \frac12\bigl((a + d) + i(c - b)\bigr)$ and $q = \frac12\bigl((a - d) + i(c + b)\bigr)$. So
$$|p|^2 + |q|^2 = \tfrac12S, \qquad |p|^2 - |q|^2 = ad - bc = D .$$
The half axes are $|p| + |q|$ and $\bigl||p| - |q|\bigr|$. So $s_1^2 + s_2^2 = 2|p|^2 + 2|q|^2 = S$ and $s_1s_2 = \bigl||p|^2 - |q|^2\bigr| = |D|$. Add twice the second to the first, or take it away.
:::

:::try tusi
A coin rolls inside a ring that is exactly twice as wide as the coin. What path does a point on the edge of the coin describe?
+++ A hint
The centre of the coin runs round the centre of the ring. How does the coin turn meanwhile, seen from outside?
+++ Ours
Let the ring have the radius $2$ and the coin the radius $1$. The centre of the coin is at $e^{it}$. If the coin rolls to the left inside the ring without slipping, it turns to the right. In a full round the coin rolls along the length $4\pi$ of the ring, which is twice its own edge. One of these two turns is taken back by going round once. So seen from outside it turns once to the right, and a point on the edge is at $e^{it} + qe^{-it}$ with $|q| = 1$. The two arms are equally long, so the ellipse is flat. The point moves to and fro on a straight line, a diameter of the ring.

In the thirteenth century Nasir al-Din al-Tusi used this to make a straight movement out of two circular ones, for the planets.
:::

## A map of the earth

No sheet of paper can show the earth as it is. How badly does a map lie? Draw a tiny circle on the globe and look at what becomes of it. For tiny circles the map is nearly linear, so an ellipse arises. Its half axes, compared with the radius of the circle, say everything about how the map lies at this place.

Let the globe have the radius $1$. Lay a sheet of paper round it like a tube that touches the equator, and unroll it later. A place with the latitude $\varphi$ is on a circle of latitude with the radius $\cos\varphi$, and on the sheet every such circle becomes as long as the equator.

:::try globe
On a first map each place is sent *horizontally* to the tube, so that a place with the latitude $\varphi$ comes to the height $\sin\varphi$. Which half axes do the ellipses have? What is right on this map, and what is wrong?
+++ A hint
How much is a small step to the east stretched, and how much a small step to the north?
+++ Ours
Let $|\varphi| < 90°$. A step to the east is stretched by $\frac1{\cos\varphi}$. For a small step to the north the height changes by $\cos\varphi$ times the step, since the derivative of $\sin\varphi$ is $\cos\varphi$. These two directions are perpendicular before and after. So the half axes are $\frac1{\cos\varphi}$ and $\cos\varphi$. Their product is $1$: all *areas* are right. So the globe has the same area as the tube, $2\pi \cdot 2 = 4\pi$, as Archimedes knew. But the shapes are wrong. At the latitude of $60°$ a circle becomes an ellipse that is four times as wide as it is high.
:::

:::try sailor
A sailor needs a map on which all *angles* are right. The circles of latitude are to be horizontal lines, as before. How must one choose the heights, and what goes wrong now?
+++ A hint
Angles are right at a place if the ellipse is a circle.
+++ Ours
If the ellipse is a circle, the small table of the map is a multiple of one that keeps lengths, and so it keeps angles. To the east the stretching is $\frac1{\cos\varphi}$ in any case. So a step to the north must be stretched just as much. The height $y$ must grow with $\varphi$ in such a way that $y' = \frac1{\cos\varphi}$. Now areas are too large by the factor $\frac1{\cos^2\varphi}$. At $60°$ this is $4$, and at $80°$ already $33$. This is why Greenland looks as large as Africa on such a map, though Africa is about fourteen times as large.
:::

This is the map of Gerhard Mercator, from 1569. Could a map be right in both ways? Then both half axes would have to be equal and have the product $1$. So they would both be $1$, and all small lengths would be right. But a piece of a globe cannot be pressed flat without stretching it somewhere.

## Quick and strong

Now back to the arm. In which directions can the hand hold a heavy load? The motors have to hold against it with the turning forces $t_1$ in the shoulder and $t_2$ in the elbow. If the hand presses with the force $F$, then the motors do as much work as the hand does. So for all speeds $w = (p, q)$ of the joints
$$t \cdot w = F \cdot Aw .$$

:::try load
Show: to press with a force of size $1$ in the direction $u_i$, the motors need a turning force $t$ of the size $s_i$. What does this mean for the hand? What happens when the arm is stretched?
+++ A hint
Put $w = v_1$ and $w = v_2$ into the equation.
+++ Ours
Let $F = u_i$. Then $t \cdot v_j = u_i \cdot s_ju_j$. This is $s_i$ for $j = i$ and $0$ otherwise. So $t = s_iv_i$, and $|t| = s_i$.

If the size of $t$ is limited, say $|t| \leq 1$, then in the direction $u_i$ one can hold the force $\frac1{s_i}$. In the direction in which the hand is quickest it is weakest, and the other way round. The figure of the forces has the same axes as the figure of the velocities, but with $\frac1{s_1}$ and $\frac1{s_2}$ in place of $s_1$ and $s_2$.

With a stretched arm $s_2 = 0$. In the direction of the arm the hand cannot move, but it can carry any load, and the motors do not notice it. (The bones do.)
:::

So a waiter carries the tray close to the shoulder, with the forearm upright. And whoever pushes a car stretches the arms.

# Where am I?
@ How does a small error in a measurement become a large one?

A ship measures its distance to two towers on the coast whose positions are known. From this it calculates where it is. But no measurement is exact. Let us say that the errors $\epsilon_1, \epsilon_2$ of the two distances satisfy $\epsilon_1^2 + \epsilon_2^2 \leq \delta^2$ with a small $\delta > 0$. Where can the ship really be?

:::piece towers
:::

*Move the ship.* The coloured figure shows where it can be, very much enlarged. Where on the sea is the position known best? Where is it nearly unknown, although both distances are measured well? Then add a third tower.

:::try smallstep
Let $e_1$ and $e_2$ be the arrows of length one that point from the towers to the ship. If the ship moves by a small step $x$, how do the distances change? Which figure does one get for the places that fit?
+++ A hint
If one moves perpendicularly to $e_1$, the first distance hardly changes. If one moves in the direction $e_1$, it changes by the whole step.
+++ Ours
In first approximation the distance to the tower $i$ changes by $e_i \cdot x$. So the changes are $Ex$, where $E$ is the table with the rows $e_1$ and $e_2$. The places that fit are the $x$ with $|Ex| \leq \delta$. If $v_1, v_2$ is the cross of $E$ and $x = x_1v_1 + x_2v_2$, then $|Ex|^2 = s_1^2x_1^2 + s_2^2x_2^2$. So the figure is an ellipse with the half axes $\frac\delta{s_1}$ and $\frac\delta{s_2}$, if $s_2 > 0$. A *small* singular value makes a *large* error.
:::

:::try angle
From the ship one sees the two towers under the angle $\theta$, with $0 < \theta < 180°$. Calculate $s_1$ and $s_2$. Where is the error smallest?
+++ A hint
Here the sum of the squares of all four entries is known.
+++ Ours
The rows have the length $1$, so $s_1^2 + s_2^2 = 2$. The product $s_1s_2$ is the area of the parallelogram of $e_1$ and $e_2$, that is $\sin\theta$. So $s_1^2$ and $s_2^2$ have the sum $2$ and the product $\sin^2\theta = (1 - \cos\theta)(1 + \cos\theta)$. Therefore they are
$$1 + |\cos\theta| \quad\text{and}\quad 1 - |\cos\theta| .$$
The largest error is $\frac\delta{s_2}$, and it is smallest if $s_2$ is as large as possible, that is for $\theta = 90°$. Then it is $\delta$. By the theorem of Thales these places lie on the circle that has the segment between the towers as a diameter.

Near the line through the towers, but not between them, $\theta$ is close to $0°$, and between them close to $180°$. In both cases $s_2$ is nearly $0$. Both distances say the same, and nobody says how far the ship is to the side.
:::

:::try manytowers
Now there are $n \geq 2$ towers, and the errors satisfy $\epsilon_1^2 + \cdots + \epsilon_n^2 \leq \delta^2$. Show that the largest error in the position is at least $\delta\sqrt{\frac2n}$. In which directions must the towers stand so that it is no larger?
+++ A hint
How large is $s_1^2 + s_2^2$?
+++ Another hint
Let $e_j = e^{i\theta_j}$ and $x = e^{i\varphi}$, as complex numbers. Then $e_j \cdot x = \cos(\varphi - \theta_j)$, and $\cos^2\psi = \frac12(1 + \cos2\psi)$.
+++ Ours
The table $E$ has $n$ rows of length $1$. The sum of the squares of its entries is $n$, and it is also $|Ev_1|^2 + |Ev_2|^2 = s_1^2 + s_2^2$, since for each row $e$ we have $(e \cdot v_1)^2 + (e \cdot v_2)^2 = |e|^2$. So $s_2^2 \leq \frac n2$, and the largest error $\frac\delta{s_2}$ is at least $\delta\sqrt{\frac2n}$. It is equal to this exactly if $s_1 = s_2$, that is if $|Ex|$ is the same for all $x$ of length $1$.

With the hint
$$|Ex|^2 = \sum_j\cos^2(\varphi - \theta_j) = \frac n2 + \frac12\sum_j\cos(2\varphi - 2\theta_j) .$$
The last sum is the inner product of the arrow with the angle $2\varphi$ and the arrow $\sum_je^{2i\theta_j}$. It is $0$ for all $\varphi$ exactly if
$$e^{2i\theta_1} + e^{2i\theta_2} + \cdots + e^{2i\theta_n} = 0 .$$
So double all angles. The doubled arrows must add up to zero. For two towers this means a right angle. For three it means that the doubled arrows form a regular star, and so for the towers directions like $0°, 60°, 120°$ or $0°, 120°, 240°$.
:::

It is the same with the satellites that tell your telephone where it is. If all those that it receives stand in the same part of the sky, the position is bad, even if there are many of them. In a deep street one sees only a strip of the sky along the street, and so the telephone is mostly wrong *across* the street, sometimes by a whole row of houses.

:::law Errors backwards
Let $A$ be an invertible real table with the singular values $s_1 \geq \cdots \geq s_n > 0$, $n \ge 1$. If one wants to find $x$ from $Ax$, and $Ax$ is known up to an error of length at most $\delta$, then $x$ is known up to an error of length at most $\frac\delta{s_n}$, and no smaller number would do in place of $\frac\delta{s_n}$.
:::

:::answer 1
**What does a linear map do to the unit sphere?** You have seen an arm, two wheels and a ship. What do the long and the short axis say, forwards and backwards?
:::

# Lay one on the other
@ How must one turn a thing so that it fits another one best?

Two people have copied the same constellation. One sheet lies askew, and both have made mistakes. How must one turn the one sheet so that the two pictures fit as well as possible? Chemists ask this about molecules, archaeologists about the pieces of a vase, and your telephone does when it recognises a face.

:::piece match
:::

*Turn the coloured figure.* Below stands the sum of the squares of the five distances between points with the same number. How small can you make it? You may also turn the sheet over.

Let the points of the first figure be the arrows $a_1, \dots, a_k$ and those of the second $b_1, \dots, b_k$. Both are laid so that their centres of gravity are at zero. We look for a map $R$ that keeps all lengths, a turn or a reflection, for which
$$|Ra_1 - b_1|^2 + \cdots + |Ra_k - b_k|^2$$
is as small as possible.

:::try twice
Show that this sum is smallest exactly if $T(R) = \sum_i b_i \cdot Ra_i$ is largest.
+++ Ours
We have $|Ra_i - b_i|^2 = |Ra_i|^2 + |b_i|^2 - 2\,b_i \cdot Ra_i$, and $|Ra_i| = |a_i|$. So the sum is
$$\sum_i|a_i|^2 + \sum_i|b_i|^2 - 2\,T(R) ,$$
and only the last part depends on $R$.
:::

:::try fit
Let $M$ be the linear map $Mx = \sum_i(a_i \cdot x)\,b_i$. Let $v_1, \dots, v_n$ be its cross, with $Mv_j = s_ju_j$, where $u_1, \dots, u_n$ are perpendicular vectors of length one. Show that $T(R) \leq s_1 + \cdots + s_n$ for all $R$, and find an $R$ for which both are equal.
+++ A hint
Write $a_i = \sum_j(a_i \cdot v_j)\,v_j$ and put this into $T(R)$.
+++ Ours
We get
$$T(R) = \sum_i\sum_j(a_i \cdot v_j)\,b_i \cdot Rv_j = \sum_jMv_j \cdot Rv_j = \sum_js_j\,u_j \cdot Rv_j .$$
Both $u_j$ and $Rv_j$ have the length $1$, so $u_j \cdot Rv_j \leq 1$, and as $s_j \geq 0$, the sum is at most $s_1 + \cdots + s_n$. Equality is reached by the $R$ that lays the one cross on the other: $Rv_j = u_j$ for all $j$. It keeps all lengths, since it takes perpendicular vectors of length one to such vectors.
:::

:::law The best fit
Let $M$ be a real table with $n \geq 1$ rows and columns and the singular values $s_1, \dots, s_n$. Among all maps $R$ that keep lengths, the greatest value of $\sum_jMv_j \cdot Rv_j$ is $s_1 + \cdots + s_n$. It is reached if $R$ takes the cross before $M$ to the cross after it.
:::

So one need not try any angles. One calculates one table, finds its cross, and is finished. Crystallographers do this since the seventies, each time when they compare two proteins with thousands of atoms.

:::try handed
In the plane one may only turn, not reflect. What is the greatest value of $T(R)$ now? Use $M(z) = pz + q\bar z$.
+++ A hint
A turn is $R(z) = uz$ with $|u| = 1$. The inner product of two complex numbers $z$ and $w$ is the real part of $\bar zw$.
+++ Ours
With the cross $1, i$ in place of $v_1, v_2$ (the calculation above works with any perpendicular vectors of length one) we get
$$\begin{aligned} T(R) &= \operatorname{Re}\bigl(\bar u(p + q)\bigr) + \operatorname{Re}\bigl(\overline{iu}\;i(p - q)\bigr)\\ &= \operatorname{Re}\bigl(\bar u(p + q)\bigr) + \operatorname{Re}\bigl(\bar u(p - q)\bigr) = 2\operatorname{Re}(\bar up) . \end{aligned}$$
This is at most $2|p|$, and it is reached for $u = \frac p{|p|}$ (if $p \neq 0$). In the same way one gets $2|q|$ for the reflections. If $|p| \geq |q|$, then $2|p| = s_1 + s_2$, and a turn is best. If $|p| < |q|$, then $2|p| = s_1 - s_2$, and a reflection would fit better.
:::

So the two wheels come back. The one that turns to the left says how well a turn fits, and the other one how well the mirror image does.

:::try nearest
Let $A$ be a real table with $n$ rows and columns. Find a map $R$ that keeps lengths and is nearest to $A$, if one adds up the squares of the differences of the entries. How far away is it?
+++ A hint
The sum of the squares of the entries of a table $B$ is $\sum_j|Bv_j|^2$, for every choice of perpendicular vectors $v_j$ of length one.
+++ Ours
With the cross $v_j$ of $A$ the sum is $\sum_j|Av_j - Rv_j|^2 = \sum_js_j^2 + n - 2\sum_jAv_j \cdot Rv_j$. By the law the last sum is at most $\sum_js_j$, with equality for $Rv_j = u_j$. So the least sum is $\sum_j(s_j^2 + 1 - 2s_j) = \sum_j(s_j - 1)^2$. [This $R$ is the turn that is hidden in $A$](A:lin.svd.polar): $A$ is a stretching along the cross $v_j$, followed by $R$.
:::

# First it grows
@ Can something that dies out become large first?

In a pond there is fertiliser. Each day a fifth of it disappears. On each gram there grow $c$ grams of algae on the next day, and of the algae a tenth dies each day. If $x$ is the amount of algae and $y$ that of fertiliser, then on the next day
$$\begin{pmatrix} x'\\ y'\end{pmatrix} = \begin{pmatrix} 0.9 & c\\ 0 & 0.8\end{pmatrix}\begin{pmatrix} x\\ y\end{pmatrix} .$$
On the diagonal stand $0.9$ and $0.8$, both smaller than $1$. So in the end everything disappears.

:::piece pond
:::

*Choose $c$.* On the first day there is one gram of fertiliser and no algae. Can the algae become ten grams, although everything dies out?

:::try bloom
Calculate how much algae there is after $n$ days. On which day is it most?
+++ A hint
The fertiliser after $k$ days is $0.8^k$. What it makes on this day is there on the day $k + 1$ and then shrinks.
+++ Ours
After $n$ days
$$x_n = c\sum_{k=0}^{n-1}0.9^{\,n-1-k}\,0.8^k = 10c\,(0.9^n - 0.8^n) .$$
For the last step multiply the sum by $0.9 - 0.8 = 0.1$: nearly everything cancels. We have $x_{n+1} > x_n$ exactly if $0.2 \cdot 0.8^n > 0.1 \cdot 0.9^n$, that is if $\left(\frac98\right)^n < 2$. This is true for $n \leq 5$ and false from $n = 6$ on. So there is most on the sixth day, namely about $2.69\,c$. For $c = 4$ this is almost eleven grams, from one gram of fertiliser.
:::

The numbers $0.9$ and $0.8$ are the *eigenvalues* of the table. They say what happens in the long run. What happens on the next day is said by the longest half axis.

:::try onestep
Let $c = 4$. By which factor can the length of $(x, y)$ grow at most in one day?
+++ A hint
Use the formula with $S$ and $D$.
+++ Ours
$S = 0.81 + 0.64 + 16 = 17.45$ and $D = 0.72$. So $s_1 + s_2 = \sqrt{18.89} \approx 4.346$ and $s_1 - s_2 = \sqrt{16.01} \approx 4.001$, and $s_1 \approx 4.17$. The length can become more than four times as large in a day, although the largest eigenvalue is $0.9$.
:::

:::try longrun
Let $\ell_n$ be the largest half axis of the $n$th power of the table, for a fixed $c$. Show that $\sqrt[n]{\ell_n}$ tends to $0.9$.
+++ A hint
The largest half axis is at least the length of each column, and at most the root of the sum of the squares of all entries. Why?
+++ Ours
The $n$th power is $\begin{pmatrix} 0.9^n & 10c(0.9^n - 0.8^n)\\ 0 & 0.8^n\end{pmatrix}$. The first column is the image of a vector of length one, so $\ell_n \geq 0.9^n$. On the other side $\ell_n^2 \leq s_1^2 + s_2^2$, and this is the sum of the squares of the entries. So
$$0.9^{2n} \leq \ell_n^2 \leq 0.9^{2n}(1 + 100c^2 + 1) .$$
Take the $2n$th root. The $2n$th root of the fixed number $2 + 100c^2$ tends to $1$.
:::

:::law Now and in the long run
Let $A$ be a real table with $n \geq 1$ rows and columns. For each real eigenvalue $\lambda$ of $A$ we have $s_n \leq |\lambda| \leq s_1$. If $A$ is symmetric, $s_1$ is the largest $|\lambda|$, and if then all $|\lambda| < 1$, no vector becomes longer, not even at the beginning.
:::

The first part is seen at an eigenvector $v$ of length one: $|\lambda| = |Av|$, and this lies between the shortest and the longest radius of the ellipsoid. For the second part one needs that a symmetric table has a cross of eigenvectors, and so its two crosses are the same.

:::try alternate
Two gardeners look after the pond in turns. The one does $A$, with $c = 4$, the other one $A^T$, in which the roles of $x$ and $y$ are exchanged. If only one of them worked, everything would die out. What happens if they work on alternate days?
+++ A hint
In two days $A^TA$ happens. What does it do to $v_1$?
+++ Ours
We have $v_j \cdot A^TAv_1 = Av_j \cdot Av_1$, and this is $0$ for $j = 2$ and $s_1^2$ for $j = 1$. So $A^TAv_1 = s_1^2v_1$. With $s_1^2 \approx 17.4$ the pond overflows: every two days there is more than seventeen times as much, if one begins with $v_1$. Two things that are harmless each for itself can be dangerous in turns.
:::

This is not a game. Water flows smoothly through a pipe if it is slow, and with whirls if it is quick. For a long time one calculated the eigenvalues of small disturbances, and found that in a round pipe all of them die out, no matter how quick the water is. But in every real pipe the whirls come. In 1993 four mathematicians, Trefethen, Trefethen, Reddy and Driscoll, showed that small disturbances can first grow by a factor of many thousands. By then they are no longer small, and the calculation with small disturbances is no longer valid.

:::answer 2
**What does a linear map do to the unit sphere?** Which questions about a map does the ellipsoid answer, and which does it not answer?
:::

# No corner is one-sided
@ How evenly can plus and minus be distributed?

In each field of this table stands $+1$ or $-1$. Choose some rows and some columns. They cut out a part of the table. How far can the sum in this part be from zero?

:::piece corner
:::

*Press the marks at the edge to choose rows and columns.* Try to make the sum as large as possible, or as small as possible.

The table has a special property: any two different rows agree in exactly half of the places. It is the worst table for somebody who looks for a one-sided corner.

:::try corner
Let a table with $n \geq 1$ rows and columns consist of $+1$ and $-1$, and let any two different rows be perpendicular to each other. Show: if one chooses $a$ rows and $b$ columns, the sum in this part is at most $\sqrt{n\,a\,b}$ in absolute value.
+++ A hint
Add up the chosen rows. How long is this vector?
+++ Another hint
The sum in the part is an inner product with a vector of zeros and ones.
+++ Ours
Let $r$ be the sum of the chosen rows. Since they are perpendicular to each other and each has the length $\sqrt n$, by Pythagoras $|r|^2 = an$. Let $e$ be the vector with $1$ in the chosen columns and $0$ elsewhere. Then $|e|^2 = b$, and the sum in the part is $r \cdot e$. By the inequality of Cauchy and Schwarz it is at most $|r||e| = \sqrt{nab}$.
:::

So in a table with a million rows and a million columns of this kind, each part with ten thousand rows and ten thousand columns contains a hundred million numbers, and their sum is at most ten million. At least $45\%$ of the numbers are plus, and at least $45\%$ minus, no matter how cleverly one chooses.

What has this to do with ellipsoids? In such a table *all* half axes are equal to $\sqrt n$. It turns the ball into a ball. And any other table of signs is worse:

:::try flat
Show: each table with $n$ rows and $n$ columns in which all entries are $+1$ or $-1$ has $s_1 \geq \sqrt n$. When is $s_1 = \sqrt n$?
+++ A hint
The sum of the squares of all $s_i$ is the sum of the squares of the entries.
+++ Ours
With the cross of $A$ the sum of the squares of all entries is $\sum_j|Av_j|^2 = s_1^2 + \cdots + s_n^2$. It is $n^2$. So the largest of the $n$ squares $s_i^2$ is at least $n$, and it is equal to $n$ exactly if all are. Then $|Ax| = \sqrt n\,|x|$ for all $x$, so $\frac1{\sqrt n}A$ keeps lengths, and this is so exactly if its rows are perpendicular vectors of length one.
:::

:::try describe
**A picture that cannot be described more briefly.** A table that is the product of a column and a row, $(x_iy_j)$, is described by $2n$ numbers in place of $n^2$. A chessboard is one: $x_i = (-1)^i$ and $y_j = (-1)^j$. Now let $H$ be a table of signs with $n$ rows and columns, whose rows are perpendicular to each other. Somebody describes it by a sum $B$ of $k$ such products, with $0 \leq k \leq n$. Show that the sum of the squares of the errors, over all $n^2$ fields, is at least $n(n - k)$.
+++ A hint
How many perpendicular vectors $v$ of length one are there for which $Bv = 0$?
+++ Ours
For $Bv = 0$ it is enough that $v$ is perpendicular to the $k$ rows $y$ that occur in the products. These conditions leave a space of dimension at least $n - k$. In it choose $n - k$ perpendicular vectors of length one, and complete them to a cross $v_1, \dots, v_n$. The sum of the squares of the errors is
$$\sum_{j=1}^n|(H - B)v_j|^2 \geq \sum_{j=1}^{n-k}|Hv_j|^2 = (n - k)\,n ,$$
because $|Hv| = \sqrt n$ for every $v$ of length one.
:::

The sum of the squares of all entries is $n^2$. So even with half of the possible products, half of the picture is still missing. In a photograph this is different: its first few $s_i$ are much larger than all others, and [one does best if one keeps only those](A:lin.svd.low-rank). A picture can be described briefly if its ellipsoid is long and thin. A ball cannot.

## Points and lines

Now zeros and ones. Take a prime $q$ and calculate modulo $q$. From this one can make a plane with only finitely many points. It has $N = q^2 + q + 1$ points and just as many lines. On each line there are $q + 1$ points, through each point go $q + 1$ lines, and through any two different points goes exactly one line. Write a table with a row for each point and a column for each line, with a $1$ if the point is on the line and a $0$ otherwise.

:::try incidence
Choose $a$ points and $b$ lines, $a, b \geq 1$. On average one expects $\frac{q+1}N\,ab$ pairs of a chosen point on a chosen line. Show that the true number differs from this by at most $\sqrt{q\,a\,b}$.
+++ A hint
For a vector $x$ with an entry for each point let $Lx$ be the vector that has the sum of $x$ over the points of each line. What is $|Lx|^2$ if the sum of all entries of $x$ is $0$?
+++ Another hint
In $|Lx|^2$ the product $x_Px_Q$ occurs as often as there are lines through $P$ and $Q$.
+++ Ours
For $x$ with the sum $0$ we have
$$|Lx|^2 = (q+1)\sum_Px_P^2 + \sum_{P \neq Q}x_Px_Q = q\sum_Px_P^2 + \Bigl(\sum_Px_P\Bigr)^2 = q\,|x|^2 .$$
So on these $x$ the map $L$ stretches in all directions by the same factor $\sqrt q$.

Let $e$ be the vector with $1$ at the chosen points. Write $e = \frac aN\mathbf 1 + x$, where $\mathbf 1$ has only ones. Then the sum of $x$ is $0$, and $|x|^2 = a - \frac{a^2}N \leq a$. Each entry of $L\mathbf 1$ is $q + 1$. The number of the pairs is the sum of $Le$ over the chosen lines, that is
$$\frac aN(q+1)\,b + (\text{the sum of } Lx \text{ over the chosen lines}) .$$
By the inequality of Cauchy and Schwarz the last sum is at most $\sqrt b\,|Lx| = \sqrt b\,\sqrt q\,|x| \leq \sqrt{qab}$ in absolute value.
:::

:::try mustmeet
Let $q = 31$. The plane has $993$ points and $993$ lines. Show: if one chooses any $173$ points and any $173$ lines, at least one of the chosen points is on one of the chosen lines.
+++ Ours
We have $a = b = 173$. One expects $\frac{32}{993} \cdot 173^2 \approx 964.5$ pairs. The error is at most $\sqrt{31} \cdot 173 \approx 963.2$. So there is more than one pair, although one has chosen fewer than a fifth of the points and of the lines.
:::

Nobody has thrown dice here, and yet the lines are spread as evenly as if they had. Such tables are used if one wants chance without dice, for nets in which each message arrives quickly, and for lists of patients that are divided fairly.

# Signs and arrows
@ And if one looks at the corners of a cube instead of a ball?

Two players sit in separate rooms. Each one is told either $1$ or $2$, chosen by the toss of a coin, and answers with yes or no. They win if they give the same answer. Only if *both* have been told $2$, they win if the answers are different. They may talk about a plan beforehand, but not afterwards.

:::try plan
Show that with a fixed plan they cannot win with a probability greater than $\frac34$.
+++ A hint
Write $+1$ for yes and $-1$ for no. The first player answers $a_1$ or $a_2$, the second one $b_1$ or $b_2$. Look at $a_1b_1 + a_1b_2 + a_2b_1 - a_2b_2$.
+++ Ours
In each of the four cases the term is $+1$ if they win and $-1$ if they lose. So if the sum is $\Sigma$, they win in $\frac{4 + \Sigma}2$ of the four cases. But
$$\Sigma = a_1(b_1 + b_2) + a_2(b_1 - b_2) ,$$
and one of the two brackets is $0$, the other one $\pm2$. So $\Sigma \leq 2$, and they win in at most three of four cases. If both always say yes, they do so.
:::

Now replace the four signs by arrows of length one in the plane, and the products by inner products.

:::piece arrows
:::

*Turn the four arrows.* With signs one cannot get more than $2$. What can you reach with arrows?

:::try arrowsbound
Show that for any four vectors $x_1, x_2, y_1, y_2$ of length one, in the plane or in any $\mathbb R^d$ with $d \ge 1$,
$$x_1 \cdot y_1 + x_1 \cdot y_2 + x_2 \cdot y_1 - x_2 \cdot y_2 \leq 2\sqrt2 .$$
+++ A hint
The table $\begin{pmatrix} 1 & 1\\ 1 & -1\end{pmatrix}$ has perpendicular rows.
+++ Another hint
$x_1 \cdot (y_1 + y_2) + x_2 \cdot (y_1 - y_2)$.
+++ Ours
The sum is $x_1 \cdot (y_1 + y_2) + x_2 \cdot (y_1 - y_2) \leq |y_1 + y_2| + |y_1 - y_2|$. The squares of these two lengths have the sum $2|y_1|^2 + 2|y_2|^2 = 4$. And two numbers $g, h \geq 0$ with $g^2 + h^2 = 4$ have at most the sum $2\sqrt2$, since $(g + h)^2 \leq 2(g^2 + h^2) = 8$.

One reaches it with $y_1 \perp y_2$, $x_1$ in the direction of $y_1 + y_2$ and $x_2$ in the direction of $y_1 - y_2$.
:::

Is this only a game with arrows? No. If the two players share two particles that have been made together, and measure them, the results behave like these arrows. [More than $2\sqrt2$ is impossible also in this way](A:ana.quantum.tsirelson), but $2\sqrt2$ can be reached. Then they win with the probability $\frac{4 + 2\sqrt2}8$, more than $85\%$, and no plan can explain it. This has been measured many times. Alain Aspect, John Clauser and Anton Zeilinger received the Nobel prize for it in 2022.

## Corners instead of a ball

The signs $(\pm1, \dots, \pm1)$ are the corners of a cube. For them the ellipsoid is no longer enough. Which corner is thrown farthest by a table? The largest half axis gives a bound, but not the answer.

:::try corners
Let $A$ be a real table with $n \geq 1$ columns, and let $S$ be the sum of the squares of its entries. Show that there is a corner $e$ of the cube, with all entries $\pm1$, for which $|Ae| \geq \sqrt S$. And show that $|Ae| \leq s_1\sqrt n$ for each corner.
+++ A hint
Choose the signs with a coin. What is the average of $|Ae|^2$?
+++ Ours
Let $c_1, \dots, c_n$ be the columns. Then $|Ae|^2 = \sum_i|c_i|^2 + \sum_{i \neq j}e_ie_j\,c_i \cdot c_j$. If the signs are tossed, each $e_ie_j$ with $i \neq j$ is $0$ on average. So the average of $|Ae|^2$ is $\sum_i|c_i|^2 = S$, and at least one corner reaches the average.

The other bound holds since $|e| = \sqrt n$ and $|Ae| \leq s_1|e|$.
:::

For a ball one finds the farthest point quickly, even with a million columns. For a cube nobody knows a method that is quick in all cases. A computer would have to go through all $2^n$ corners, or be content with something that is not quite right. And here the arrows help. The best *arrows* can be found quickly, as exactly as one likes. And from arrows one can make signs:

:::try line
Two arrows $x$ and $y$ of length one in the plane form the angle $\theta$, with $0 \leq \theta \leq \pi$. Draw a line through zero in a random direction. Each arrow gets a sign, $+$ on the one side and $-$ on the other. What is the average of the product of the two signs?
+++ Ours
The signs are different exactly if the line runs between the two arrows. Since the line has two directions, its angle is uniform in an interval of length $\pi$, and it separates them with the probability $\frac\theta\pi$. So the average of the product is
$$\left(1 - \frac\theta\pi\right) - \frac\theta\pi = 1 - \frac{2\theta}\pi .$$
For $\theta = 0$ it is $1$, for a right angle $0$ and for opposite arrows $-1$, just as with $x \cdot y = \cos\theta$. In between the two are a little different.
:::

:::law Arrows are not much better than signs
There is a number $K$ with the following property. Let $(m_{ij})$ be any real table. If $\sum_{i,j}m_{ij}s_it_j \leq 1$ for all signs $s_i, t_j$, then $\sum_{i,j}m_{ij}\,x_i \cdot y_j \leq K$ for all vectors $x_i, y_j$ of length one, no matter in how many dimensions. One can take $K = 1.783$.
:::

[The proof](A:ana.interpolation.grothendieck) begins with the random line. It bends the arrows beforehand so that the little difference disappears. Alexander Grothendieck found the theorem in 1953, for quite other reasons. It says that the ball in any number of dimensions sees the cube almost correctly, with an error that never becomes larger than this one factor.

# Your turn
@ Where is there a cross that nobody has noticed?

## Four problems

:::try planes
**Two planes.** In a space with four dimensions two planes $E$ and $F$ go through zero. They may have only the point $0$ in common. Show that one can choose perpendicular vectors $e_1, e_2$ of length one in $E$ and $f_1, f_2$ in $F$ so that $e_1 \perp f_2$ and $e_2 \perp f_1$. So two planes have *two* angles, one between $e_1$ and $f_1$ and one between $e_2$ and $f_2$. Find two planes for which both angles are $45°$, and show that then each arrow in $E$ makes the angle $45°$ with $F$.
+++ A hint
Let each arrow of $E$ throw its perpendicular shadow on $F$. This is a linear map from one plane to another.
+++ Ours
Let $P$ be the map that sends each $x \in E$ to its shadow in $F$. So $P(x) \cdot f = x \cdot f$ for all $f \in F$. By the law it has a cross: $e_1, e_2$ in $E$ with $P(e_i) = s_if_i$ and perpendicular $f_1, f_2$ of length one in $F$. (If some $s_i = 0$, choose $f_i$ so that this is right.) Then $e_1 \cdot f_2 = P(e_1) \cdot f_2 = s_1f_1 \cdot f_2 = 0$, and in the same way $e_2 \cdot f_1 = 0$. And $e_i \cdot f_i = s_i$ is the cosine of the angle.

Let $E$ consist of all $(x, y, 0, 0)$ and $F$ of all $(x, y, x, y)$. The shadow of $(x, y, 0, 0)$ on $F$ is $\frac12(x, y, x, y)$: the difference $\frac12(x, y, -x, -y)$ is perpendicular to $F$. Its length is $\frac1{\sqrt2}$ times the length of $(x, y, 0, 0)$. So both singular values are $\frac1{\sqrt2} = \cos45°$, the image of the circle is a circle, and each arrow in $E$ makes the angle $45°$ with its shadow.
:::

:::try samelength
**All equally long.** Let $A$ be a real table with $n \geq 1$ rows and columns. The cross $v_1, \dots, v_n$ has images that are perpendicular, but usually of different lengths. Show that there is also a cross whose images are all *equally long*, but usually not perpendicular. How long are they?
+++ A hint
For each cross $w_1, \dots, w_n$ the sum $\sum_j|Aw_j|^2$ is the same.
+++ Another hint
If one image is longer than the average and another one shorter, turn these two vectors of the cross in their plane.
+++ Ours
The sum is always $s_1^2 + \cdots + s_n^2$, the sum of the squares of the entries. So the common length must be $r$ with $r^2 = \frac1n(s_1^2 + \cdots + s_n^2)$.

Take any cross in which as many images as possible have the length $r$. Suppose that not all have it. Then, since the average is $r^2$, there are $w_i$ and $w_j$ with $|Aw_i| < r < |Aw_j|$. Turn $w_i$ and $w_j$ together in their plane through a quarter of a turn. In doing so $w_i$ moves continuously to $\pm w_j$. The length of the image of the first vector moves continuously from $|Aw_i|$ to $|Aw_j|$. So at some moment it is $r$. At this moment we have a cross with one more image of the length $r$, since the others have not been touched and neither of the two had it. This is a contradiction.
:::

:::try twoorders
**In the other order.** Show that $A$ and its transpose $A^T$ have the same singular values. Do $AB$ and $BA$ have the same ones too, for square tables $A$ and $B$?
+++ A hint
What does $A^T$ do to $u_i$? Remember that $A^Tu \cdot v = u \cdot Av$.
+++ Ours
We take $A$ square, with $n$ rows. The $u_1, \dots, u_n$ can be chosen as a cross, also if some $s_i$ are $0$. Then $A^Tu_i \cdot v_j = u_i \cdot s_ju_j$, and this is $s_i$ for $j = i$ and $0$ otherwise. So $A^Tu_i = s_iv_i$. The cross $u_1, \dots, u_n$ goes to perpendicular vectors with the same lengths $s_i$. (For tables that are not square it is the same, if one adds rows or columns of zeros.)

For products it is wrong. Let $A = \begin{pmatrix} 1 & 0\\ 0 & 0\end{pmatrix}$ and $B = \begin{pmatrix} 0 & 1\\ 0 & 0\end{pmatrix}$. Then $AB = B$ has the singular values $1, 0$, but $BA = 0$. The eigenvalues of $AB$ and $BA$ are the same. The singular values see more.
:::

:::try corrected
**A calculation that is repaired.** Somebody wants to calculate the map $R$ that is hidden in an invertible real table $A$ with $n \geq 1$ rows, the $R$ with $Rv_i = u_i$. The person begins with $X_0 = A$ and calculates again and again
$$X_{k+1} = \tfrac12\bigl(X_k + (X_k^{-1})^T\bigr) .$$
Show that this tends to $R$.
+++ A hint
What does $X_k$ do to $v_i$?
+++ Another hint
What does $(A^{-1})^T$ do to $v_i$? Use the last problem.
+++ Ours
All $s_i$ are positive. Since $Av_i = s_iu_i$, we have $A^{-1}u_i = \frac1{s_i}v_i$. By the last problem $(A^{-1})^Tv_i = \frac1{s_i}u_i$. So $X_1v_i = \frac12\bigl(s_i + \frac1{s_i}\bigr)u_i$. The crosses remain the same, and only the numbers change: each $s$ is replaced by $\frac12\bigl(s + \frac1s\bigr)$, and again and again.

For $s > 0$ we have $\frac12\bigl(s + \frac1s\bigr) - 1 = \frac{(s-1)^2}{2s} \geq 0$. So after the first step all numbers are at least $1$, and for $s \geq 1$ this is at most $\frac{s-1}2$, since $\frac{s-1}s \leq 1$. So the distance from $1$ is at least halved in each further step, and near $1$ it becomes much smaller still. In the end each $v_i$ goes to $u_i$, and the map is $R$.
:::

## Still open

**How much better are arrows than signs?** The smallest number $K$ for which the law about arrows and signs is true is not known. Since the eighties one has known that it is at least $1.6769$, and since 1977 that it is at most $1.7823$. In 2026 a preprint with the help of a computer lowered the upper bound to $1.7813$, and another one raised the lower bound in the twenty-sixth place after the point. The two walls hardly move, and between them there is a lot of room.

**Tables without a full corner.** Choose zeros and ones for a table with $n$ rows and $n$ columns. How many ones can it have if nowhere four rows and four columns cross in sixteen ones? One knows that it is at most about $n^{7/4}$, and that one can reach about $n^{5/3}$. For two rows and two columns, planes like the one above give the answer, and for three and three one also knows the right power of $n$. For four and four one does not.

:::answer 3
**What does a linear map do to the unit sphere?** Answer for the last time. Say what is always there, which numbers belong to it, and for what one can use them.
:::

:::ours
**Our answer.** It makes an ellipsoid of it, possibly a flat one. Before the map there is a cross of perpendicular directions, and it goes to a cross again. The lengths of its images, the singular values, are the half axes. They belong to the map alone.

With them one can read many things. The largest one says how much a vector can grow in one step, the smallest one how much an error grows if one goes back. For the robot's arm quick and strong are reciprocal to each other. Whoever wants to lay one figure on another lays the one cross on the other, and the sum of the singular values says how well it fits. If all of them are equal, the map prefers no direction, and then there is also no part of a table in which plus or minus collects.

The ellipsoid does not say what happens if one repeats the map. For this one needs the eigenvalues, because the cross after the map is not the cross before it. And if one replaces the ball by a cube, the ellipsoid gives only a bound.
:::

:::found
- Why a hand is strongest where it is slowest
- That each linear map of the plane consists of two wheels that turn against each other
- How to calculate the two half axes from the four entries
- Why two towers fix the position best if one sees them under a right angle
- What a map of the earth can show correctly, and what not at the same time
- How one turns a figure so that it fits another one best, without trying
- That something can grow tenfold although it dies out in the end
- Why perpendicular rows of signs have no one-sided corner, why such a table cannot be described briefly, and what this says about points and lines
- That arrows can do more than signs, and only by a factor that is the same for all tables
:::
