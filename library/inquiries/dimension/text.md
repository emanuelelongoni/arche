title: One out, one in
question: Why do all bases have the same size?
design: dimension
needs: bases and coordinates, tables of numbers and their product, polynomials
colour: #7c2c50
form: chapters

# One out, one in
@ Can you cut this net in two?

A net of wires joins two lamps, $A$ and $B$. You have scissors, and I have glue. You begin and cut a wire. Then I cover a wire with glue, and it can never be cut again. Then it is your turn, and so on. If you separate the two lamps, you have won. If a path of glued wires leads from $A$ to $B$, I have won.

:::piece game
:::

*Press a wire to cut it.* Play at least three times before you read on. You begin, there are only ten wires, and nevertheless it does not work. Afterwards change sides. The machine cuts now, and you can glue. Are you able to win each time?

Claude Shannon thought of this game around 1950. The secret is in the colours. Press "Show two colours".

The ten wires have been divided into five blue ones and five golden ones. Each colour alone joins all six points, and none contains a loop. A net that is in one piece and has no loop is called a *tree*. So there are two trees here on the same points, and they have no wire in common.

:::try swap
Let $S$ and $T$ be two trees on the same points. Somebody cuts the wire $s$ of $S$. Show that there is a wire $t$ in $T$ with which $S$ can be repaired: without $s$ and with $t$ it is a tree again.
+++ A hint
Into how many pieces does $S$ fall if one cuts $s$? Now walk along $T$ from one end of $s$ to the other.
+++ Ours
Without $s$ the tree $S$ falls into exactly two pieces. It does fall apart, for if there were still a path between the ends of $s$, this path and $s$ would have made a loop before. And with $s$ all is joined, so there are not more than two pieces.

In $T$ there is a path from one end of $s$ to the other. It begins in the one piece and ends in the other, so on some wire $t$ it goes over from the one to the other. This wire joins the two pieces. So $S$ without $s$ and with $t$ is in one piece. It has no loop, because a loop that contains $t$ would lead back from one piece to the other without $t$.
:::

:::try glue
Now find the plan by which the one with the glue always wins, although the other one begins.
+++ A hint
Let the glued wires belong to both trees.
+++ Ours
At the beginning there are two trees without a common wire. I see to it that after each of my moves there are two trees made of wires that have not been cut, and that every wire which they have in common is glued.

You cut a wire $s$. If it belongs to neither tree, nothing is broken. If it belongs to one of them, then only to one, since common wires are glued. By the last task there is a wire $t$ in the other tree with which I can repair the broken one. It was not in the broken one, so it is not a common wire yet. I glue it, and from now on it belongs to both.

So with each such answer the trees have one wire more in common. (If you have cut a wire that belongs to neither, I take any wire $t$ of the first tree that is not common yet, and glue it. If I add it to the second tree, a loop arises. In the loop there is a wire that does not belong to the first tree, and I leave it out.) After as many answers as a tree has wires, the two trees are the same, and all is glued. A path from $A$ to $B$ is in it.
:::

The plan contains more than a game. *One out, one in*: what falls out of one tree can be replaced by something from the other. Nobody has demanded that the two trees should be alike in shape or have the same number of wires. That comes out by itself.

:::try alike
Show that any two trees on the same finitely many points have the same number of wires.
+++ A hint
Turn $S$ into $T$, one wire at a time.
+++ Ours
If $S$ has a wire $s$ that is not in $T$, take it out and put in a wire $t$ of $T$ as above. This $t$ was not in $S$, since otherwise it would have joined the two pieces before. The number of wires stays the same, and there is one more wire that belongs to both. So this comes to an end. Then every wire of $S$ is in $T$. If $T$ had one more, this one would make a loop, because $S$ already joins its two ends. So now $S = T$, and the number has never changed.
:::

For five points or for a thousand, a tree has always as many wires, whatever it looks like. (It is one wire less than there are points: think of the tree in which one point is joined to all others.) You will meet this again and again: one looks for the *smallest* thing that reaches everything, or for the *largest* thing that contains nothing superfluous. One can go about it very differently. And at the end one always counts the same number.

:::answer 0
A first answer, however rough. **Why do all bases have the same size?**
:::

# The cheapest net
@ When is it wise to be greedy?

Seven villages are to be joined by roads. For each possible road the price is known. It is enough if one can get from each village to each other one, perhaps with detours. Which roads does one build?

:::piece cheap
:::

*Press a road to build it, and once more to take it away.* Look for the cheapest net. Nobody will tell you a method. Which one have you used?

There is a method for people without patience. Go through the roads from the cheapest to the dearest. Build each, unless it closes a loop. Never look ahead and never regret. In most matters of life this is a bad plan. One takes the largest piece now and pays for it later. Here it is different, and this is due to the exchange.

To see how far it goes we leave the map and speak of *vectors*. These are things that can be added and multiplied by numbers: arrows, lists, polynomials. A list of vectors *spans* a space if every vector of the space can be combined from them. It is *independent* if none of its vectors can be combined from the others. A *basis* is a list that is both.

:::law One out, one in
Let a space be spanned by $n$ vectors. Then no independent list in it has more than $n$ members. So if a space has a basis with $n$ members, every other basis has $n$ members too.
:::

The number $n$ is the *dimension* of the space. The law is proved by exchanging. Take an independent list and put its vectors one after the other into the spanning list. Each time one of the old vectors can leave, because the new one is a combination of them, and one can solve for an old one that occurs in it. There is always such an old one, since the new vectors alone do not combine to each other. So [each new vector finds its place](A:lin.exchange.steinitz), and there are at most $n$ places.

:::read R:dev.lin.dimension.size.changing-places | How is one basis exchanged for another?
Open it for the full proof, and for a second one that solves equations and exchanges nothing.
:::

What have roads to do with vectors? Give each village its own coordinate, and write for the road between the villages $i$ and $j$ a list with a $1$ in the places $i$ and $j$ and otherwise zeros. And calculate with the two numbers $0$ and $1$ alone, where $1 + 1 = 0$.

:::try loops
Show that roads are independent, in this kind of calculating, exactly if they contain no loop.
+++ A hint
What is the sum of the roads on a loop? And if a sum of different roads is $0$, how many of these roads end in each village?
+++ Ours
On a loop each village belongs to exactly two of the roads. So the sum has $1 + 1 = 0$ in each place, and each road is the sum of the others. The roads are not independent.

Conversely let the roads be dependent. Then some of them, at least one, have the sum $0$, for the only numbers that can stand in front of them are $0$ and $1$. So in each village an even number of these roads ends. Walk along one of them. In the village where you arrive there is another one on which you can go on. Since there are finitely many villages, you come at some time to a village for the second time, and there a loop has been closed.
:::

So trees are bases, namely of the space that all roads together span. That they all have the same number of wires is a special case of the law.

:::try greedy
Let finitely many vectors be given, each with a price, and let them span a space with $n \geq 1$ dimensions. Greed goes through them from the cheapest to the dearest and takes each that is not a combination of those already taken. Show that this gives a cheapest basis. Even more is true: for each $k$ the vector number $k$ of the greedy basis is at most as dear as the vector number $k$ of any other basis taken from them, if both are ordered by price.
+++ A hint
Suppose that $t_k$ is cheaper than $g_k$, where $g_1, \dots, g_n$ is the greedy basis and $t_1, \dots, t_n$ is another one. Compare $t_1, \dots, t_k$ with $g_1, \dots, g_{k-1}$.
+++ Ours
At the end every given vector is a combination of those that were taken. So greed finds a basis $g_1, \dots, g_n$.

Suppose that $t_k$ is cheaper than $g_k$. Then all of $t_1, \dots, t_k$ are cheaper than $g_k$. They are $k$ independent vectors, and $g_1, \dots, g_{k-1}$ span a space with only $k - 1$ dimensions. By the law not all $t_i$ can lie in it. Take a $t_i$ that is no combination of $g_1, \dots, g_{k-1}$. Greed had it in hand before $g_k$. At this moment only some of $g_1, \dots, g_{k-1}$ had been taken, and so $t_i$ would have been taken. But then it would be one of $g_1, \dots, g_{k-1}$. This is a contradiction.

So greed is at least as good in every single place, and therefore in the sum too.
:::

For the roads this says something that one would not have expected. If there are several cheapest nets, they have the same *list of prices*. And whoever wants to make the dearest road in the net as cheap as possible, and does not care about the sum, may take the same net.

:::answer 1
**Why do all bases have the same size?** You have seen the same number for trees and for lists of vectors. What was used, and what was not needed?
:::

# Six lines
@ How many lines can keep the same distance from each other?

Put pencils through one point so that any two of them enclose the same angle. In the plane one can do it with three pencils, at $60$ degrees. With four it is impossible. How many are possible in space?

Three are easy: the edges at the corner of a room. Is there room for more, if one gives up the right angle?

:::piece lines
:::

*Six lines go through the middle of a box, two in each of three planes.* With the slider you open and close all three pairs in the same way. Between the six lines there are $15$ angles, but because of the symmetry only two different ones occur. Find a place where the two agree. Is there another one?

:::try golden
The lines go through $(0, 1, h)$, $(0, 1, -h)$ and the points that arise from these two if one moves the coordinates round. For which $h > 0$ are all $15$ angles equal? The cosine of the angle between two lines is $\frac{|u \cdot v|}{|u||v|}$, where $u \cdot v$ is the sum of the products of the coordinates.
+++ Ours
All six arrows have the same length. So it is enough to compare $|u \cdot v|$. For the two in one plane it is $|1 - h^2|$. For two in different planes only one coordinate is not zero in both, and one of the two has $\pm1$ there and the other one $\pm h$. So it is $h$. The equation $|1 - h^2| = h$ has two positive solutions,
$$h = \frac{1 + \sqrt5}2 \quad\text{and}\quad h = \frac{-1 + \sqrt5}2 .$$
These are the golden ratio and the number $1$ divided by it. The cosine is $\frac h{1 + h^2} = \frac1{\sqrt5}$ in both cases.
:::

The six lines join the opposite corners of the icosahedron, the body with twenty triangles. Six lines are possible in space. And seven?

One can turn and try for a long time. There are infinitely many positions, and a proof has to exclude all of them. The dimension of the space, $3$, is no help at first, for the lines are far from independent. But one may look at the lines in *another* space.

:::try tables
Let $u_1, \dots, u_m$ be arrows of length $1$ on $m$ lines in the space with $n \ge 1$ coordinates, and let $(u_i \cdot u_j)^2 = c$ for all $i \neq j$, with one and the same $c < 1$. Make from each arrow $u$ the table $U$ with the entry $u_ku_l$ in the row $k$ and the column $l$. Show that these $m$ tables are independent. What follows for $m$?
+++ A hint
Multiply two tables place by place and add everything up. What does this give for $U_i$ and $U_j$?
+++ Another hint
If $a_1U_1 + \dots + a_mU_m = 0$, multiply in this way by $U_j$. You get $m$ equations for the numbers $a_i$. Subtract two of them.
+++ Ours
The product place by place, added up, is
$$\sum_{k,l} u_ku_lv_kv_l = \Bigl(\sum_k u_kv_k\Bigr)^2 = (u \cdot v)^2 .$$
So for $U_i$ and $U_j$ it is $c$ if $i \ne j$, and $1$ if $i = j$. If $\sum a_iU_i = 0$, it follows for each $j$ that
$$a_j + c\sum_{i \neq j} a_i = 0, \quad\text{that is}\quad (1 - c)\,a_j = -c\sum_i a_i .$$
The right side is the same for all $j$, and $1 - c \neq 0$. So all $a_j$ are the same number $a$. Then $(1 - c)\,a = -c\,m\,a$, and $1 - c + cm$ is positive. So $a = 0$. The tables are independent.

They are symmetric to the diagonal. A symmetric table is fixed by the entries on the diagonal and above it, and these are $1 + 2 + \dots + n = \frac{n(n+1)}2$ numbers. This is the dimension of the space of the symmetric tables. So $m \leq \frac{n(n+1)}2$.
:::

:::law Lines with equal angles
In the space with $n \geq 1$ real coordinates at most $\frac{n(n+1)}2$ different lines through one point can enclose the same angle, each two of them.
:::

For $n = 2$ this is $3$, and for $n = 3$ it is $6$. Seven pencils are impossible, and nobody had to look at a single position. The trick has two parts. One moves the things into a space where they *are* independent. And one counts the dimension of this space. Then the law about exchanging does the rest, and it does not care that the new space has nothing to do with pencils.

:::try twentyeight
In seven dimensions the bound is $28$. Look at the lists of eight numbers of which two are $3$ and six are $-1$. Show that they give $28$ lines with equal angles in a space with seven dimensions.
+++ Ours
There are $\binom82 = 28$ such lists. In each the sum of the numbers is $6 - 6 = 0$. The lists with the sum $0$ form a space of dimension $7$, since one can choose seven numbers and the eighth is fixed.

For each list $u \cdot u = 9 + 9 + 6 = 24$. If two lists have one $3$ in the same place, then
$$u \cdot v = 9 - 3 - 3 + 5 = 8 .$$
If they have none in the same place, $u \cdot v = 4 \cdot (-3) + 4 = -8$. So the cosine of the angle is always $\frac8{24} = \frac13$. And no two lists are multiples of each other.
:::

In $23$ dimensions there are $276$ such lines, again as many as the bound allows. For most other dimensions the bound is not reached.

# The ninth point
@ What do eight points know?

Draw three lines, and then three others across them, so that nine crossings arise. A *cubic curve* consists of the points at which a polynomial in $x$ and $y$ of degree at most $3$ is zero, one that is not zero everywhere. The three lines together are such a curve, for one can multiply their equations. And the other three lines are one too.

:::piece nine
:::

*Press a crossing, and the curve has to go through it.* With "Another curve" you get another one through the same points. At the beginning it moves about freely. With each point it loses a freedom. Take eight of the nine points, in any order that you like, and look at the ninth.

:::try ten
A polynomial of degree at most $3$ in $x$ and $y$ has ten coefficients. Show: through any nine points of the plane there goes a cubic curve.
+++ Ours
The ten coefficients are in front of $1$, $x, y$, $x^2, xy, y^2$, and $x^3, x^2y, xy^2, y^3$. That the polynomial is zero at a given point is one linear equation for them. Nine equations with ten unknowns and zeros on the right always have a solution in which not everything is $0$: each equation makes the dimension of the space of the solutions smaller by at most one. So at least one dimension is left.
:::

By the same count at least *two* dimensions are left for eight points. So one can still choose, and "Another curve" does choose. But all the curves that you get go through the ninth point. It is as if the eight points knew it.

:::try ninth
Let $a_1, a_2, a_3$ and $b_1, b_2, b_3$ be lines so that each $a_i$ meets each $b_j$ in one point $p_{ij}$, and let these nine points be different. Let $P$ be a polynomial of degree at most $3$ that is zero at all of them except perhaps $p_{33}$. Show that it is zero at $p_{33}$ as well. (Write $a_i$ also for the polynomial of degree $1$ that is zero on this line.)
+++ A hint
On the line $a_1$ the polynomial $P$ becomes a polynomial in one variable, and so does $B = b_1b_2b_3$. Which zeros do the two have there?
+++ Another hint
For a suitable number $c$ the polynomial $P - cB$ is zero on the whole line $a_1$. So one can divide it by $a_1$. Go on in the same way with $a_2$ and $a_3$.
+++ Ours
On the line $a_1$, with a parameter $t$, $B$ becomes a polynomial in $t$ of degree exactly $3$, since no $b_j$ is parallel to $a_1$. It has three different zeros there, at $p_{11}, p_{12}, p_{13}$. $P$ becomes a polynomial of degree at most $3$ with the same zeros. So there it is a multiple $cB$.

The polynomial $P - cB$ is zero on all of $a_1$. So it is $a_1Q$ with a polynomial $Q$ of degree at most $2$. (Choose coordinates in which $a_1$ is the line $x = 0$. A polynomial that is zero for $x = 0$ has an $x$ in every term.)

At $p_{21}, p_{22}, p_{23}$ both $P$ and $B$ are zero, but $a_1$ is not, for $a_1$ meets $b_j$ only in $p_{1j}$. So $Q$ is zero at these three points of the line $a_2$. As its degree is at most $2$, it is zero on the whole line, and $Q = a_2L$ with $L$ of degree at most $1$. At $p_{31}$ and $p_{32}$ neither $a_1$ nor $a_2$ is zero. So $L$ is zero at two points of $a_3$, and it is $d\,a_3$ with a number $d$. Altogether
$$P = c\,b_1b_2b_3 + d\,a_1a_2a_3 .$$
And this is zero at $p_{33}$.
:::

So the space of the cubics through eight of the points has exactly two dimensions, spanned by the two triples of lines. The first eight points give eight independent conditions, and the ninth gives none. Nine conditions are not always nine conditions. *Counting gives a bound in one direction only.* Gabriel Cramer and Leonhard Euler stumbled over this around 1750. Nine points should fix a cubic curve, so they thought, and nevertheless two such curves can have nine points in common.

One can make a famous theorem out of it, almost for nothing.

:::piece hexagon
:::

*Pull the six points along the curve.* Join them in turn, $1$ to $2$, $2$ to $3$, and so on back to $1$. Opposite sides are drawn in the same colour. Each pair of them meets somewhere, and the three meeting points always seem to lie on one line.

:::try pascal
Prove it, for six different points on an ellipse, if opposite sides are not parallel. (This is a theorem of Blaise Pascal, who was sixteen years old at the time.)
+++ A hint
Take the sides alternately as the lines $a_1, a_2, a_3$ and $b_1, b_2, b_3$. Where are the nine crossings?
+++ Another hint
The ellipse is given by a polynomial of degree $2$. Multiply it by the equation of a line.
+++ Ours
Let $a_1, a_2, a_3$ be the sides $12$, $34$, $56$ and $b_1, b_2, b_3$ the sides $45$, $61$, $23$. The sides that are next to each other meet in the six points. The opposite sides meet in three points $X = 12 \cap 45$, $Y = 34 \cap 61$ and $Z = 56 \cap 23$. No line has more than two points in common with an ellipse, so $X, Y, Z$ are not on the ellipse. They are different too: if $X = Y$, then the sides $12$ and $61$ would have the points $1$ and $X$ in common, and they would be the same line. For the other pairs it is the same. So we have nine different crossings.

Let $P$ be the equation of the ellipse times the equation of the line through $X$ and $Y$. It has the degree $3$ and is zero at the six points, at $X$ and at $Y$. That is eight of the nine crossings. So $P(Z) = 0$. As $Z$ is not on the ellipse, it lies on the line $XY$.
:::

# At most one, so at least one
@ How does one find something without looking for it?

"With this table I needed less than half of a quarter of an hour to find that the tenth powers of the first $1000$ numbers have the sum
$$91409924241424243424241924242500 ."$$
Jacob Bernoulli wrote that, more or less, more than three hundred years ago. He had a formula for it. For the first powers everybody knows such formulas: $1 + 2 + \dots + n = \frac{n(n+1)}2$, and $1^2 + \dots + n^2 = \frac{n(n+1)(2n+1)}6$.

A polynomial $S$ is a formula for the sum of the squares if $S(0) = 0$ and if from $S(x)$ to $S(x + 1)$ always the next square is added, $(x+1)^2$.

:::piece steps
:::

*Change the three numbers in $S$ until each step is the next square.* Everything goes in sixths. With patience it works, and one sees that there is only one solution.

But is there a polynomial for *every* power? One can calculate it for the tenth and for the hundredth. Here is a way that calculates nothing.

:::try powersums
Let $k \geq 0$. Show that there is a polynomial $S$ of degree at most $k + 1$ with $S(0) = 0$ and $S(x + 1) - S(x) = (x+1)^k$. Why is then $S(n) = 1^k + 2^k + \dots + n^k$?
+++ A hint
Look at the map that sends a polynomial $S$ to the polynomial $S(x+1) - S(x)$. What does it do to the degree?
+++ Another hint
Compare the dimension of the space of the polynomials of degree at most $k + 1$ with $S(0) = 0$ and the dimension of the space of the polynomials of degree at most $k$. What does the map send to zero?
+++ Ours
If $S$ has the degree at most $k+1$, then $S(x+1) - S(x)$ has the degree at most $k$, since the highest powers cancel. So the map $D$ with $D(S) = S(x+1) - S(x)$ is a linear map from the space $V$ of the polynomials of degree at most $k + 1$ with $S(0) = 0$ to the space $W$ of the polynomials of degree at most $k$. Both have the dimension $k + 1$: the powers $x, \dots, x^{k+1}$ and $1, \dots, x^k$ are bases.

If $D(S) = 0$, then $0 = S(0) = S(1) = S(2) = \dots$, and a polynomial with infinitely many zeros is $0$. So $D$ loses nothing. Independent vectors go to independent ones, and the $k + 1$ images of a basis of $V$ are $k + 1$ independent vectors in $W$. By the law they are a basis of $W$, for otherwise one could add one more. So $D$ reaches everything, and $(x+1)^k$ too.

Finally $S(n) = \bigl(S(n) - S(n-1)\bigr) + \dots + \bigl(S(1) - S(0)\bigr) + S(0) = n^k + \dots + 1^k$.
:::

:::law Losing nothing and reaching everything
Let $f$ be a linear map between two spaces of the same finite dimension. If $f$ sends only $0$ to $0$, then it reaches everything. And if it reaches everything, it sends only $0$ to $0$.
:::

This is a remarkable exchange. That there is a solution is often difficult to show, for one has to come up with something. That there is *at most one* is often easy: assume two, subtract, and look at the difference. The law sells the one for the other.

:::read R:dev.lin.dimension.equal.two-for-one | What does equal dimension buy?
There the law is proved with care, and you see what else one gets for the same price.
:::

:::try mean
Show that every polynomial $q$ with real coefficients is a *moving average* of exactly one polynomial $p$: $q(x) = \int_x^{x+1} p(t)\,dt$ for all $x$.
+++ Ours
Let $q$ have the degree at most $d$. If $p$ has the degree $e$ and the first coefficient $a \neq 0$, then $\int_x^{x+1} p$ is a polynomial whose first term is again $ax^e$, because $\int_x^{x+1} t^e\,dt = \frac{(x+1)^{e+1} - x^{e+1}}{e+1}$ begins with $x^e$. So the averaging is a linear map from the polynomials of degree at most $d$ to themselves, and only $0$ goes to $0$. By the law it reaches $q$. And $p$ is unique among all polynomials, because the difference of two solutions would be a polynomial with the average $0$.
:::

It works in places too where one does not think of a space at first. Many people learn at school to get rid of a root in a denominator. For $\frac1{3 + \sqrt2}$ one multiplies above and below by $3 - \sqrt2$. And for $\frac1{2 + 3\sqrt[3]2 - \sqrt[3]4}$?

:::try roots
Show: if $a, b, c$ are fractions and $z = a + b\sqrt[3]2 + c\sqrt[3]4$ is not $0$, then $\frac1z$ is again of the form $a' + b'\sqrt[3]2 + c'\sqrt[3]4$ with fractions $a', b', c'$.
+++ A hint
Let $K$ be the set of all numbers of this form. It is a space, if one multiplies by fractions only. What does multiplication by $z$ do to it?
+++ Ours
$K$ is spanned by $1, \sqrt[3]2, \sqrt[3]4$, so its dimension is at most $3$, and it is finite. A product of two numbers from $K$ lies in $K$ again, because $\sqrt[3]2 \cdot \sqrt[3]4 = 2$ and $\sqrt[3]4 \cdot \sqrt[3]4 = 2\sqrt[3]2$.

So multiplication by $z$ is a linear map from $K$ to $K$. If $zw = 0$, then $w = 0$, because these are real numbers and $z \neq 0$. By the law the map reaches everything, also the number $1$. So there is a $w$ in $K$ with $zw = 1$.
:::

For example $\frac1{1 + \sqrt[3]2 + \sqrt[3]4} = \sqrt[3]2 - 1$. One can see this one at once from $(x - 1)(x^2 + x + 1) = x^3 - 1$. For the others one *knows* that there is something to find before one has begun to calculate. And the proof has nowhere used which root it is.

:::try inpowers
Let $A$ be a table with $n \ge 1$ rows and $n$ columns that has an inverse. Show that $A^{-1}$ is a sum of multiples of $1, A, A^2, A^3, \dots$
+++ A hint
How large is the space of all tables with $n$ rows and $n$ columns?
+++ Ours
It has the dimension $n^2$. So the $n^2 + 1$ tables $1, A, A^2, \dots, A^{n^2}$ are not independent, and there are numbers $c_i$, not all $0$, with $\sum c_iA^i = 0$. Let $c_j$ be the first of them that is not $0$. Multiply $j$ times by $A^{-1}$. This leaves
$$c_j\,1 + c_{j+1}A + c_{j+2}A^2 + \dots = 0 .$$
The part after $c_j\,1$ is $A$ times a table $C$ that is made of powers of $A$. So $A\cdot\bigl(-\frac1{c_j}C\bigr) = 1$, and $-\frac1{c_j}C$ is the inverse.
:::

So the way back is hidden in the way there. Whoever can only do the step $A$, again and again, and can add and multiply by numbers, can also undo it.

:::answer 2
**Why do all bases have the same size?** And what is it good for? Name a case in which you have learned something about lines, curves or numbers from the size of a space alone.
:::

# Cards without a line
@ How many cards can lie on a table without a line?

Three trays of nine places make $27$ places. A place has three coordinates, each $0$, $1$ or $2$: which tray, which row, which column. Three different places form a *line* if in each coordinate the three numbers are either all the same or all different.

:::piece cards
:::

*Lay as many cards as you can, so that no line arises.* Eight are possible with patience. Nine are possible too. Ten are not.

In the card game Set there are four coordinates instead of three: number, colour, shape and filling. It has $81$ cards, and one can lay at most $20$ of them without a line. How does it go on? With $n$ coordinates there are $3^n$ places. Which part of them can one fill?

:::try sumzero
Calculate with $0, 1, 2$ so that only the rest after division by $3$ counts. Show: three different places $x, y, z$ form a line exactly if $x + y + z = 0$ in each coordinate. And if $x + y + z = 0$ and two of them are equal, then all three are.
+++ Ours
In one coordinate the sum of three numbers from $0, 1, 2$ is divisible by $3$ if they are all equal or if they are $0, 1, 2$ in some order. If exactly two are equal, say $a, a, b$, the sum is $2a + b = b - a$ up to a multiple of $3$, and it is not zero. This is the first claim. The second follows by the same calculation: $x = y$ gives $z = -2x = x$.
:::

For a long time one knew only that the part that can be filled tends to $0$, and very slowly at that, as far as one could prove. Then, in May 2016, Jordan Ellenberg and Dion Gijswijt found a proof of a few pages for much more, only days after a similar idea of Ernie Croot, Vsevolod Lev and Péter Pál Pach. It is a proof by dimension. We follow the form that Terence Tao gave to it.

:::law Cards without a line
A set of places with $n \geq 1$ coordinates that contains no line has at most $3 \cdot 2.756^n$ places.
:::

So its part of all $3^n$ places falls at least as fast as $3 \cdot 0.919^n$. We need a small tool first.

:::try many
Let $H$ be a space of dimension $d$ that consists of lists of $m$ numbers. Show that $H$ contains a list in which at least $d$ places are not $0$.
+++ A hint
Take a list $v$ in $H$ with as many places other than $0$ as possible, and suppose that there are fewer than $d$ of them.
+++ Ours
Suppose that $v$ has the largest possible number $s$ of places other than $0$, and $s < d$. To be $0$ at these $s$ places is $s$ linear conditions on the lists of $H$. As $s < d$, there is a $w \neq 0$ in $H$ that satisfies them. Then $v + w$ agrees with $v$ at the $s$ places, and it is not $0$ at each place where $w$ is not $0$. So it has more places other than $0$ than $v$. This is a contradiction.
:::

Now let $A$ be a set of places without a line. We make a cube of numbers: for $x, y, z$ in $A$ let $T(x, y, z) = 1$ if $x + y + z = 0$, and otherwise $T(x, y, z) = 0$. As $A$ contains no line, $T(x,y,z) = 1$ happens only for $x = y = z$. So in this cube there are ones on the diagonal and otherwise zeros.

A *slice* is a cube of the form $f(x)\,g(y, z)$, or $f(y)\,g(x, z)$, or $f(z)\,g(x, y)$. So one variable is separated from the other two.

:::try slices
Show that the cube $T$ is not a sum of fewer than $|A|$ slices. (All numbers here are $0, 1, 2$, with the calculation modulo $3$.)
+++ A hint
For a *square* table with ones on the diagonal it is known: it is not a sum of fewer than $|A|$ products $f(y)\,g(z)$, because such a sum has at most as many independent rows as it has terms. Turn the cube into a square.
+++ Another hint
Let $p$ of the slices be of the first kind. Look for a list $h$ on $A$ with $\sum_x h(x)f(x) = 0$ for all $p$ functions $f$ in them. Multiply $T$ by $h(x)$ and add up over all $x$.
+++ Ours
Let $T$ be a sum of $p$ slices of the first kind, $q$ of the second and $r$ of the third, and suppose that $p + q + r < |A|$.

The lists $h$ on $A$ with $\sum_x h(x)f(x) = 0$ for the $p$ functions $f$ form a space of dimension at least $|A| - p$. By the last task it contains an $h$ with at least $|A| - p$ places other than $0$.

Now multiply $T(x,y,z)$ by $h(x)$ and add up over all $x$. From $T$ there arises the square table with $h(y)$ on the diagonal, and otherwise zeros. It has at least $|A| - p$ independent rows. On the other side the slices of the first kind disappear. A slice $f(y)\,g(x, z)$ becomes $f(y) \cdot \sum_x h(x)g(x,z)$, a product of a function of $y$ and a function of $z$, and so do the slices of the third kind. A sum of $q + r$ such products has at most $q + r$ independent rows. So $|A| - p \leq q + r$, against our assumption.
:::

So a large set $A$ needs many slices. On the other hand $T$ has a formula, and with it one gets along with few.

:::try few
Show that $T$ is a sum of at most $3M$ slices, where $M$ is the number of lists $(e_1, \dots, e_n)$ with entries $0, 1, 2$ and a sum of at most $\frac{2n}3$.
+++ A hint
Modulo $3$ we have $1 - s^2 = 1$ for $s = 0$, and $1 - s^2 = 0$ for $s = 1$ and $s = 2$.
+++ Another hint
Multiply out $\prod_i\bigl(1 - (x_i + y_i + z_i)^2\bigr)$. Each term is a product of powers of the $x_i$, of the $y_i$ and of the $z_i$. How large is the smallest of the three degrees at most?
+++ Ours
By the hint $T(x,y,z) = \prod_{i=1}^n\bigl(1 - (x_i+y_i+z_i)^2\bigr)$. This is a polynomial of degree $2n$. Each of its terms is a number times a product $x^ay^bz^c$, where $x^a = x_1^{a_1}\cdots x_n^{a_n}$, and so on. The exponents are $0$, $1$ or $2$, and the three degrees have together at most $2n$. So one of them is at most $\frac{2n}3$.

Collect all terms in which the degree in $x$ is at most $\frac{2n}3$, and sort them by $x^a$. For each $x^a$ one gets $x^a$ times something in $y$ and $z$, which is one slice. This makes at most $M$ slices. Sort the terms that are left in the same way by $y^b$, and those that are then left by $z^c$.
:::

Both together give $|A| \leq 3M$. It remains to estimate $M$. For each number $u$ between $0$ and $1$
$$(1 + u + u^2)^n = \sum_e u^{e_1 + \dots + e_n} \geq M\,u^{2n/3} ,$$
because each of the $M$ lists contributes at least $u^{2n/3}$. So $M \leq \bigl((1 + u + u^2)\,u^{-2/3}\bigr)^n$, and for $u = 0.6$ the bracket is $2.7552$. This proves the law.

Look back at what has happened. There were cards on a table. Nothing was a vector. Then a cube of numbers was made of them, which needs $|A|$ slices because of its diagonal, and which gets along with $3M$ because of its formula. In between stands nothing but the counting of dimensions.

# When the size says nothing
@ How large is a hotel with infinitely many rooms?

Everything up to now rested on finite numbers. What is left if there is no last basis vector?

The law that no independent list is longer than a spanning one makes the bases of a space equally large in the infinite case too. That is still true: [between any two bases there is an exact pairing](A:lin.further.basis-size). But the size is now worth much less.

:::try shift
Let $V$ be the space of all endless lists of numbers $(a_0, a_1, a_2, \dots)$. Give a linear map from $V$ to $V$ that sends only $0$ to $0$ and does not reach everything. Give another one that reaches everything and sends more than $0$ to $0$.
+++ Ours
Moving to the right, $(a_0, a_1, \dots) \mapsto (0, a_0, a_1, \dots)$, loses nothing, but it does not reach any list that begins with something other than $0$. Moving to the left, $(a_0, a_1, a_2, \dots) \mapsto (a_1, a_2, \dots)$, reaches everything, but it sends $(1, 0, 0, \dots)$ to $0$.
:::

It is the hotel with endlessly many rooms, in which all rooms are taken and in which there is still room for a guest, if each guest moves on by one door. In such a house one can no longer conclude from "nobody was turned away" that there is no empty room.

:::try lineplane
Show that there is a pairing $f$ between the real line and the plane, so that each point of the plane belongs to exactly one number, with $f(x + y) = f(x) + f(y)$ for all numbers $x$ and $y$.
+++ A hint
Consider both as spaces in which one multiplies only by *fractions*. How large is a basis?
+++ Another hint
[An infinite set $B$ can be paired with the set of all pairs from it](A:set.size.square). Conclude that $B$ can be cut into two parts, each as large as $B$.
+++ Ours
Let $B$ be a basis of the real numbers, if one multiplies only by fractions. It is infinite, because finitely many numbers have only a list of combinations, and the real numbers do not fit on a list. The plane has the basis that consists of all $(b, 0)$ and all $(0, b)$ with $b$ in $B$. These are two copies of $B$.

Two copies of $B$ are at least as large as $B$ and at most as large as the set of all pairs from $B$, which can be paired with $B$. So they can be paired with $B$ itself. Take such a pairing between the two bases, and extend it to all combinations. This is a linear map in both directions, so it is a pairing between the line and the plane that respects adding.
:::

So for somebody who can only add, the line and the plane are the same. (Nobody can write such a pairing down. To have the basis one needs the axiom of choice.) That the plane has more dimensions than the line is seen only by those who may multiply by *all* real numbers or who know what it means to be near. The dimension is not a property of the points. It belongs to the numbers with which one multiplies.

## Numbers with which one cannot divide

When we exchanged vectors, we solved for one of them. For this one has to divide. What if one cannot?

:::try twothree
Take the whole numbers, and allow only whole numbers in front of them. Then $2, 3$ span everything, since $1 = 3 - 2$, and neither of them can be left out. And $1$ alone spans everything as well. So two lists, from which nothing can be left out, have different lengths. Is this a contradiction to the law? What fails in the proof?
+++ Ours
It is no contradiction, for $2, 3$ is not independent: $3 \cdot 2 - 2 \cdot 3 = 0$. With fractions one could conclude from such a relation that one of the two is a multiple of the other. With whole numbers one cannot, because one would have to divide by $3$ or by $2$. So "nothing can be left out" and "independent" are no longer the same. The exchange fails too: if one puts $1 = 3 - 2$ into the list $2, 3$, it can take the place of either, but if one puts $5 = 2 + 3$ into the list $1$, then $5 = 5 \cdot 1$ cannot replace it.
:::

:::try modtwo
Nevertheless, show that the lists of $m$ whole numbers and the lists of $n$ whole numbers are different as spaces with whole numbers, if $m \neq n$: there is no pairing between them that respects adding.
+++ A hint
One has to find something that one can count. When do two lists differ by twice a list?
+++ Ours
A pairing $f$ that respects adding sends $2v$ to $2f(v)$. So two lists differ by the double of a list exactly if their images do. Sort the lists of $m$ numbers into classes, where two belong to the same class if they differ by the double of a list. The class depends on which entries are odd. So there are $2^m$ classes, and on the other side $2^n$. From $2^m = 2^n$ it follows that $m = n$.
:::

So the size can be saved here, by going to a world where one can divide, that of $0$ and $1$. In the same way one gets it for all kinds of numbers in which $xy = yx$. [And without this rule?](A:mod.first.rank)

:::try onetwo
Now let the "numbers" be tables with endlessly many rows and columns, in which each column contains only finitely many entries other than $0$. One can add and multiply them. Show that a table $X$ can be written in exactly one way as $X = YP + ZQ$ with tables $Y$ and $Z$, for two fixed tables $P$ and $Q$. So the space of the tables has a basis with one member, namely $1$, and another one with two.
+++ A hint
The table $X$ is the list of its columns $x_0, x_1, x_2, \dots$ Two such lists can be put together to one like a pack of cards.
+++ Ours
Let $Y$ consist of the columns $x_0, x_2, x_4, \dots$ and $Z$ of the columns $x_1, x_3, x_5, \dots$ From $Y$ and $Z$ one gets $X$ back by shuffling, and in one way only.

It remains to write the shuffling as a multiplication. In a product $YP$ the column $j$ is the combination of the columns of $Y$ with the numbers from the column $j$ of $P$. So let the column $2i$ of $P$ have its only $1$ in the row $i$, and let the columns $2i + 1$ be zero. Then $YP$ has the columns $y_0, 0, y_1, 0, \dots$ In the same way let the column $2i + 1$ of $Q$ have its only $1$ in the row $i$, and let the other columns be zero. Then $YP + ZQ$ has the columns $y_0, z_0, y_1, z_1, \dots$

So everything has exactly one name in the basis $P, Q$, and also exactly one in the basis $1$, namely $X = X \cdot 1$.
:::

Here one is two, and for the same reason also three and four. [It is an honest example](A:mod.first.eg-no-rank), with adding and multiplying and all the rules except $xy = yx$ and dividing. So the law that all bases are equally large is not a matter of words. It is a property of the numbers in front.

# Your turn
@ In which space do you count?

In each problem there is a space that does not occur in the question. Find it, and count.

## Four problems

:::try pinned
**Every drawn curve has an equation.** A point moves in the plane, and at the time $t$ its two coordinates are $x = p(t)$ and $y = q(t)$ with polynomials $p$ and $q$. Show that there is a polynomial $F(x, y)$, not $0$, with $F(p(t), q(t)) = 0$ for all $t$. So the whole path lies on a curve with an equation.
+++ A hint
Let $p$ and $q$ have degrees at most $d \ge 1$. Put them into all products $x^iy^j$ with $i, j \leq N$. In which space do the results lie?
+++ Ours
There are $(N+1)^2$ products $x^iy^j$ with $0 \le i, j \leq N$. With $x = p(t)$ and $y = q(t)$ they become polynomials in $t$ of degree at most $2Nd$. These form a space of dimension $2Nd + 1$. For $N = 2d$ we have
$$(N+1)^2 = 4d^2 + 4d + 1 > 4d^2 + 1 = 2Nd + 1 .$$
So there are more products than dimensions, and there is a relation $\sum c_{ij}\,p(t)^iq(t)^j = 0$ in which not all $c_{ij}$ are $0$. Take $F = \sum c_{ij}x^iy^j$.
:::

:::try needles
**A needle in every direction.** Let $p$ be a prime number. In the plane of the pairs $(x, y)$ of numbers modulo $p$ a *line* consists of the $p$ points $u + tv$ for all $t$, where $v \neq (0,0)$ is its direction. Somebody has marked a set of points that contains a line in every direction. Show that at least $\frac{p(p+1)}2$ points are marked, a little more than half of all.
+++ A hint
If fewer are marked, there is a polynomial $P(x, y)$ of degree at most $p - 1$ that is zero at all of them, and has a coefficient other than $0$.
+++ Another hint
Let $d$ be the degree of $P$, and $P_d$ the part that consists of the terms of degree $d$. In $P(u + tv)$ the number in front of $t^d$ is $P_d(v)$.
+++ Ours
The products $x^iy^j$ with $i + j \leq p - 1$ are $1 + 2 + \dots + p = \frac{p(p+1)}2$ in number. If fewer points were marked, there would be fewer conditions than coefficients. So there would be a polynomial $P$ of degree at most $p - 1$, with some coefficient other than $0$, that is zero at all marked points. Let $d$ be its degree. We have $d \geq 1$, because a constant other than $0$ has no zeros and at least one point is marked.

Let $v$ be a direction and $u + tv$ a marked line. Then $P(u + tv)$ is a polynomial in $t$ of degree at most $d < p$ with $p$ zeros. So all its coefficients are $0$, also $P_d(v)$, the one in front of $t^d$. This holds for every direction, in particular for $v = (1, s)$ with all $p$ values of $s$. But $P_d(1, s)$ is a polynomial in $s$ of degree at most $d < p$, and with $p$ zeros it has only the coefficients $0$. These are the coefficients of $P_d$. So $P_d = 0$, against the choice of $d$.
:::

:::try double
**Exchange in both directions.** Let $b_1, \dots, b_n$ and $c_1, \dots, c_n$ be two bases of a space, $n \ge 1$. Show that $b_1$ can be exchanged for one of the $c_j$ so that *both* lists remain bases: the first with $c_j$ in the place of $b_1$, and the second with $b_1$ in the place of $c_j$.
+++ A hint
Write $b_1$ as a combination of the $c_j$, and each $c_j$ as a combination of the $b_i$. When does the exchange work on one side, and when on the other?
+++ Ours
Let $b_1 = \sum_j \gamma_jc_j$, and let $\beta_j$ be the number in front of $b_1$ in the name of $c_j$ in the first basis. In the first list one may replace $b_1$ by $c_j$ exactly if $\beta_j \neq 0$, for then one can solve for $b_1$. In the second list one may replace $c_j$ by $b_1$ exactly if $\gamma_j \neq 0$.

Compare the number in front of $b_1$ on both sides of $b_1 = \sum_j\gamma_jc_j$. This gives $1 = \sum_j \gamma_j\beta_j$. So for at least one $j$ the product $\gamma_j\beta_j$ is not $0$, and with this $j$ both exchanges work.
:::

:::try obtuse
**Pushing away.** How many arrows can one have in the space with $n \geq 1$ dimensions so that each two of them enclose an angle of more than $90$ degrees, that is, $u_i \cdot u_j < 0$ for all $i \ne j$?
+++ A hint
In the plane there are three. Suppose that there are $n + 2$. Then the first $n + 1$ are not independent.
+++ Another hint
Bring the negative numbers of the relation to the other side, and multiply the two sides with each other. Afterwards use the last arrow, which was left out.
+++ Ours
At most $n + 1$. Suppose that there are $u_1, \dots, u_{n+2}$. The first $n + 1$ of them have a relation in which not all numbers are $0$. Bring those with a negative number to the other side:
$$w = \sum_{i \in I} a_iu_i = \sum_{j \in J} b_ju_j \quad\text{with all } a_i, b_j > 0 ,$$
where $I$ and $J$ have no member in common, and at least one of them, say $I$, is not empty. Then
$$w \cdot w = \sum_{i \in I,\, j \in J} a_ib_j\,u_i \cdot u_j \leq 0 ,$$
so $w = 0$. But then $0 = w \cdot u_{n+2} = \sum_{i \in I} a_i\,u_i \cdot u_{n+2} < 0$. This is a contradiction.

And $n + 1$ are possible: the arrows from the centre of a regular body with $n + 1$ corners, such as a triangle or a tetrahedron, to its corners. (For $n = 1$ these are two opposite arrows.) As lists: in the space of the lists of $n + 1$ numbers with the sum $0$ take the ones with $n$ in one place and $-1$ in all others. Two of them have the product $-2n + (n - 1) = -(n+1)$.
:::

## Still open

**How many cards?** Let the largest set of places without a line with $n$ coordinates have about $\lambda^n$ places, for large $n$. From above we have $\lambda \leq 2.756$. From below there are constructions. In November 2026 ZeHua Lu announced one that gives $\lambda > 2.2304$. Nobody knows what $\lambda$ is, and not even whether the proof with the slices could be sharp.

**Equal angles.** The bound $\frac{n(n+1)}2$ is reached in $2$, $3$, $7$ and $23$ dimensions. Is there any other dimension, larger than $1$, in which it is reached? Nobody has found one, and nobody has shown that there is none.

:::answer 3
**Why do all bases have the same size?** Answer for the last time. Say which step in the proof is the decisive one, what one can do with the number once one has it, and with which numbers in front it goes wrong.
:::

:::ours
**Our answer.** Because one basis can be turned into the other one step by step, one vector out and one in, and in no step does the number change. A new vector can take the place of any old one that occurs in its name, for then one can solve for the old one. So an independent list is never longer than a spanning one. The decisive step is a division. With whole numbers the exchange fails, and the size has to be saved by another idea. With endless tables in front it cannot be saved: there one and the same space has a basis with one member and another one with two.

Once the number is there, one can use it without thinking of the exchange any more. Greed finds the cheapest net. If more things lie in a space than it has dimensions, there is a relation between them, and so every curve that is drawn by polynomials has an equation. If things are independent, there are not more of them than the space has dimensions, and so there are at most six lines with equal angles, and few cards without a line. Mostly the art lies in finding the space, for in the question it does not occur.

And between two spaces of the same finite dimension "at most one" means the same as "at least one". So one gets a formula for the sums of the powers without calculating it. In spaces without a finite basis this is over. There a map can lose nothing and still leave something out, and as far as adding is concerned the line and the plane are the same.
:::

:::found
- How to win a game with two trees, and why all trees on the same points have the same number of wires
- That for cheapest nets, and for bases with prices, greed is not only good but best in every place
- Why at most $\frac{n(n+1)}2$ lines can have equal angles, and six in space that do
- That cubic curves through eight of nine crossings pass through the ninth, and Pascal's theorem from it
- How one shows that there is a formula for $1^k + \dots + n^k$ without finding it
- The proof that sets of cards without a line are small
- That the line and the plane cannot be told apart by adding
- A space with a basis of one member and a basis of two
:::
