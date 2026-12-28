title: Either a way or a reason
question: What do the linear measurements of a space know about it?
design: dual
needs: bases, linear maps, polynomials; an integral or two in the fifth and sixth chapters
colour: #3f6212
form: chapters

# Weights on a board
@ How do you prove that something cannot be done?

Thirty-six cells in a square, and bars that are four cells long and one cell wide. Can one cover the square with nine bars? The number of cells fits, for $36 = 9 \cdot 4$. If you try, there is always something left over. But one can try for a long time, and nobody has proved anything by failing.

Here is another way. Put a *weight* on each cell, positive or negative. If every bar weighs $0$, wherever it lies, then everything that can be covered by bars weighs $0$ too. If the whole board does not weigh $0$, the bars cannot cover it.

:::piece board
:::

*Press a cell to change its weight.* Find weights for which each of the $36$ possible bars weighs $0$, but not the board. It is a good idea to begin with one row, and to see what the bars demand of the next.

:::try diagonal
Which weights work for the board with $6$ rows and $6$ columns? Do they also work with $10$ rows and $10$ columns?
+++ A hint
If one shifts a bar by one cell, it loses one cell and gains another. So what must be true of two cells that are four steps from each other in the same row?
+++ Another hint
Let the weight depend only on the sum of the row and the column. Then the bars that lie and the bars that stand demand the same.
+++ Ours
Two cells of a row with four steps between them must have the same weight. So number the rows and the columns from $0$, and let the weight of the cell depend on the remainder of (row + column) on division by $4$: let it be $1$ for the remainder $1$, let it be $-1$ for the remainder $3$, and otherwise $0$. Each bar contains each remainder once, so it weighs $0$.

The $6 \times 6$ board can be cut into bars except for the square with the rows and columns $4$ and $5$: the first four rows consist of standing bars, and the first four cells of the last two rows are lying bars. In the square that is left the remainders are $0, 1, 1, 2$. So it weighs $2$, and the whole board weighs $2$. With ten rows and columns it is the same: everything can be cut into bars, except for the square with the rows and columns $8$ and $9$, and again the remainders are $0, 1, 1, 2$.
:::

So no board of these two sizes can be covered. And this reason is of another kind than a long search. Anybody can check it in a minute.

:::try bars
Let a board with $m \geq 1$ rows and $n \geq 1$ columns be covered by bars with $k \ge 1$ cells. Show that $k$ divides $m$ or $k$ divides $n$.
+++ A hint
Suppose that neither is true. Cut off whole bars until a small rectangle with $a$ rows and $b$ columns is left, with $0 < a \leq b < k$, say. Let the weight again depend only on the remainder of (row + column) on division by $k$.
+++ Another hint
How often does each remainder occur in the small rectangle? Find two that do not occur equally often.
+++ Ours
Let $a$ and $b$ be the remainders of $m$ and $n$, neither of them $0$. If we give weights to the remainders of (row + column) on division by $k$, and these $k$ weights have the sum $0$, then every bar weighs $0$. The board can be cut into bars except for a rectangle with $a$ rows and $b$ columns, and we count from its corner. (The numbering is shifted by multiples of $k$, and that changes no remainder.) Let $a \leq b$, the other case is the same.

The sum row + column is $a - 1$ in exactly $a$ cells of this rectangle, one in each row. The sum $k - 1$ occurs in $a + b - k$ cells if this is positive, and otherwise in none. As $b < k$, that is fewer than $a$. Larger sums do not come into question for these two remainders, since the largest one is $a + b - 2$, and it is smaller than $k + a - 1$.

So put the weight $1$ on the remainder $a - 1$ and the weight $-1$ on the remainder $k - 1$. All bars weigh $0$, and the board does not. So it cannot be covered.
:::

If $k$ divides one of the two sides, it is of course easy to cover the board. So for rectangles the weights tell the whole truth: either there is a way, or there is a weight which objects.

The same can happen without any board.

:::try circle
On a circle stand $n \geq 3$ whole numbers. In one move one may choose two neighbours and add $1$ to both. Can one make all numbers equal? Begin with $1, 0, 1, 0, 0, 0$. For which $n$ does it always work, and what decides in the other cases?
+++ A hint
Give the places on the circle the weights $1, -1, 1, -1, \dots$ in turn. For which $n$ is that possible all the way round?
+++ Another hint
If $n$ is odd, show that one can raise all numbers by $1$ except for a single one of your choice.
+++ Ours
*Even $n$.* Give the places in turn the weights $1$ and $-1$. A move changes the sum with these weights by $1 - 1 = 0$. If all numbers are equal, the sum is $0$. So it must be $0$ at the beginning. For $1, 0, 1, 0, 0, 0$ it is $2$, and one never succeeds.

If the sum is $0$, it works. Allow at first that a move is also taken back. Use the pair of the places $1$ and $2$ to make the first number $0$, then the pair $2$ and $3$ to make the second number $0$, and so on up to the pair $n - 1$ and $n$. All numbers except the last are $0$ now, and as the sum with the weights has remained $0$, the last one is $0$ too. If moves have been taken back, let $m$ be so large that each pair has been taken back at most $m$ times, and add each pair $m$ times more. This raises all numbers by $2m$, and now only real moves are left.

*Odd $n$.* It always works. Leave out one place. The other $n - 1$ places can be divided into neighbouring pairs, and one move on each pair raises all numbers but one. So one can let any number fall behind the others by $1$, as often as one wants, until all are equal.
:::

So here too there is either a way or a weight. For odd $n$ there is no weight that could object, because the signs do not fit together round the circle, and then there is indeed nothing to object to.

Let us say what a weight is. To each figure of cells belongs a number, and if one puts two figures together, the numbers add up. Such a thing is called a *linear measurement*: a map $f$ from a space to the numbers with $f(v + w) = f(v) + f(w)$ and $f(cv) = c\,f(v)$. A temperature at a place is a linear measurement of the weather map. The price is one of the shopping basket. The value $p(7)$ is one of the polynomial $p$. The measurements of a space $V$ can themselves be added and multiplied by numbers, and so they form a space too. It is called the *dual* space of $V$, and is written $V^*$.

:::answer 0
A first answer, however rough. **What do the linear measurements of a space know about it?**
:::

# If nothing objects
@ Is silence a proof?

A weight that objects is a proof that there is no way. And if *no* weight objects? Does it follow that there is a way?

Here is a figure of eight cells, and dominoes of two cells. Try to give a weight for which each domino in the figure weighs $0$ and the whole figure does not. It is impossible: neighbouring cells must have opposite weights, and four cells are of the one sort and four of the other. No weight objects. And yet the figure cannot be covered. The two cells at the top both need the one between them.

:::piece signed
:::

*Something is possible nevertheless.* Here a domino may lie several times in the same place, and also *minus once*. Press on the border between two cells to change the number there. In the end each cell should be covered exactly once, if one adds up with signs.

:::try signs
Find the solution and show that there is only one. How can one see from the figure that it needs a negative number?
+++ Ours
Begin at the ends. A cell with only one neighbour can be covered only by the domino with this neighbour, so this domino counts $1$. At the top that gives $1$ and $1$. The cell between them is now covered twice, so the domino that goes down from it must count $-1$. The next one must count $2$, the one after it $-1$, and the two below $1$ and $1$. At each step there was only one possibility.
:::

This is not an accident. If we allow *adding with any numbers in front*, then silence is a proof.

:::law Either a way or a reason
Let $w_1, \dots, w_n$ and $v$ be vectors of a space. Then exactly one of two things is true. Either $v = c_1w_1 + \dots + c_nw_n$ with suitable numbers. Or there is a linear measurement $f$ with $f(w_1) = \dots = f(w_n) = 0$ and $f(v) = 1$.
:::

:::try either
Prove it.
+++ A hint
A linear map may be prescribed on a basis in any way. Which basis is suitable here?
+++ Ours
Both cannot be true, for from the first it would follow that $f(v) = 0$.

Let the first be false. Choose from $w_1, \dots, w_n$ as many as possible that are independent. The others are combinations of them. As $v$ is none, these together with $v$ are independent. Complete them to a basis, and let $f$ be the linear map that has the value $1$ at $v$ and $0$ at all other members of the basis. Then $f$ is $0$ at all $w_i$.
:::

The space may be of [any dimension](A:lin.dual.separate), and instead of finitely many vectors one can take a whole subspace. So a subspace is known completely if one knows which measurements vanish on it. One can describe it from within, by what spans it, or from without, by what is zero on it.

:::read R:dev.lin.dual.annihilator.equations-of-a-subspace | What does a subspace become among the measurements?
Open it if you want to see how a list of spanning vectors is turned into a list of equations, and how the dimensions of the two add up.
:::

There is one more way to say the law, and one meets it in every system of equations. *If a system of linear equations has no solution, this can be shown by adding the equations.* One multiplies the equations by suitable numbers and adds them up, and gets $0 = 1$.

:::try nosolution
Deduce this from the law. The system consists of $m$ equations for the unknowns $x_1, \dots, x_n$, with $m, n \geq 1$.
+++ A hint
Write the numbers in front of $x_1$ in the $m$ equations into a column $w_1$, and so on, and the right sides into a column $v$.
+++ Ours
The system says $x_1w_1 + \dots + x_nw_n = v$. If there is no solution, there is a linear measurement $f$ of the columns with $f(w_i) = 0$ for all $i$ and $f(v) = 1$. A linear measurement of the lists with $m$ entries has the form $f(y) = c_1y_1 + \dots + c_my_m$. Multiply the equation number $j$ by $c_j$ and add everything up. In front of each $x_i$ stands $f(w_i) = 0$, and on the right side $f(v) = 1$.
:::

Somebody who has solved a system can show the solution, and everybody can check it by putting it in. Somebody who claims that there is none can show the numbers $c_j$, and everybody can check them by adding up. Neither has to be believed.

## Whole numbers have another kind of measurement

In the figure the numbers in front came out whole. In general the law promises only fractions, or whatever numbers one allows. With coins this makes a difference. There are only coins of $6$ and of $10$. Can one pay $7$, if the other person can give change?

:::try coins
With fractions one can: $7 = \frac76 \cdot 6$. So no linear measurement objects. What does object?
+++ Ours
Whether a number is even or odd. Every sum of coins and of returned coins is even, and $7$ is odd. This is also a measurement that respects adding. But its values are not numbers. They lie on a clock with two hours, on which $1 + 1 = 0$.
:::

So let a *clock measurement* be a map $f$ whose values lie on a circle of circumference $1$, where one adds by going round, with $f(v + w) = f(v) + f(w)$. The remainder on division by $2$ is one, if the odd numbers go to $\frac12$.

:::try clock
Let $w_1, \dots, w_n$ and $v$ be lists of $k \ge 1$ whole numbers. Show: either $v$ is a sum of *whole* multiples of the $w_i$, or there is a clock measurement of the lists of whole numbers that is $0$ at all $w_i$ and not at $v$.
+++ A hint
Let $G$ be the set of all sums of whole multiples of the $w_i$. Begin with $f = 0$ on $G$, and give $f$ a suitable value at $v$. For which whole numbers $m$ does $mv$ lie in $G$?
+++ Another hint
Now add the lists $e_1, \dots, e_k$ one after the other, those with a single $1$. What must be considered when $f(e_i)$ is chosen?
+++ Ours
Both cannot be true, for $f$ respects adding and subtracting.

Let $v$ not be in $G$. If a positive multiple of $v$ lies in $G$, let $mv$ be the first one. Then $m \geq 2$. Put $f(v) = \frac1m$. Otherwise put $f(v) = \frac12$. In both cases $f(g + jv) = j\,f(v)$ is a good definition for all $g$ in $G$ and whole $j$. For if $g + jv = g' + j'v$, then $(j - j')v$ lies in $G$, so $j - j'$ is a multiple of $m$ (or $0$), and $f$ gives the same.

Now let $f$ be defined on some set $H$ that is closed under adding and subtracting, and let $e$ be a list that is not in $H$. If no positive multiple of $e$ lies in $H$, choose $f(e) = 0$. Otherwise let $me$ be the first positive multiple in $H$. On the circle there is a point whose $m$-fold is $f(me)$, for one can divide the arc by $m$. Choose it as $f(e)$. As before, $f(h + je) = f(h) + j\,f(e)$ is a good definition. Do this for $e_1, \dots, e_k$ in turn. Then $f$ is defined on all lists.
:::

The proof shows what the measured values have to be able to do. One must be able to *divide* them. Among the numbers one can. On the circle one can too, and it has in addition points like $\frac12$ that become zero if one doubles them. The whole numbers can do neither. If somebody measured only with whole numbers, they would be blind in many places.

:::try blind
Show that there is only one map $f$ from the fractions to the *whole* numbers with $f(x + y) = f(x) + f(y)$, namely the one that is always $0$.
+++ Ours
Let $f(x) = m$. For each $n \geq 1$ we have $x = \frac xn + \dots + \frac xn$ with $n$ terms. So $m = n\,f\left(\frac xn\right)$, and $m$ is divisible by every $n \ge 1$. Only $0$ is.
:::

# Soldiers
@ Can a measurement forbid something without being zero?

A line divides an endless board. Below it stand soldiers, as many as you like, but finitely many, each in a cell of its own. Above it is the desert. A soldier may jump over a neighbour, to the right, to the left, up or down, into the empty cell behind. The one over whom somebody has jumped leaves the board. How far does a soldier get into the desert?

:::piece soldiers
:::

*Press a soldier and then the cell to which it shall jump.* The first row is easy, with two soldiers. For the second row one needs four, for the third eight. The fourth row can be reached with twenty. That is a hard puzzle, and in the piece one has to go about it very economically.

And the fifth row? John Conway asked himself this question in the sixties. The answer surprised many people. One cannot reach it, not with a million soldiers.

Again we look for weights. Choose a cell $T$ in the fifth row above the line. Give each cell the weight $\sigma^d$, where $d$ is the number of steps to $T$, counted along rows and columns, and where $0 < \sigma < 1$. The army weighs as much as all its soldiers together.

:::try jump
What does a jump do to the weight of the army? Choose $\sigma$ so that no jump can make it heavier.
+++ A hint
If a soldier jumps towards $T$, the distances of the three cells are $d + 2$, $d + 1$ and $d$. Two weights disappear, and one arises.
+++ Ours
At a jump towards $T$ the weight changes by $\sigma^d - \sigma^{d+1} - \sigma^{d+2} = \sigma^d(1 - \sigma - \sigma^2)$. Choose the positive $\sigma$ with $\sigma + \sigma^2 = 1$, that is $\sigma = \frac{\sqrt5 - 1}2 = 0.618\dots$ Then such a jump changes nothing.

At a jump away from $T$ the cells have the distances $d$, $d+1$ and $d + 2$, and $\sigma^{d+2} - \sigma^{d+1} - \sigma^d$ is negative. If the soldier jumps across the row or the column of $T$, the distances are $1$, $0$ and $1$ steps more than the distance of the cell in the middle, and the change is negative as well. So the army never becomes heavier.
:::

:::try army
How heavy can the army be at the beginning? Compare this with the weight of a soldier in the cell $T$.
+++ A hint
Fill the whole half of the board below the line. The nearest row has the distance $5$ from $T$. Add up one row first.
+++ Ours
The cell $T$ has the weight $\sigma^0 = 1$. In a row whose nearest cell has the distance $k$ all cells together weigh
$$\sigma^k(1 + 2\sigma + 2\sigma^2 + \dots) = \sigma^k\left(1 + \frac{2\sigma}{1 - \sigma}\right) = \sigma^k\left(1 + \frac2\sigma\right) ,$$
because $1 - \sigma = \sigma^2$. The rows with $k = 5, 6, 7, \dots$ together have
$$\begin{aligned} \frac{\sigma^5}{1 - \sigma}\left(1 + \frac2\sigma\right) &= \sigma^3 + 2\sigma^2\\ &= \sigma(1 - \sigma) + 2\sigma^2\\ &= \sigma + \sigma^2 = 1 . \end{aligned}$$
So the *full* half board weighs exactly as much as one soldier in $T$. A finite army leaves cells free, so it weighs less than $1$. It never becomes heavier. So no soldier ever arrives at $T$.
:::

:::law Conway's soldiers
No finite army below the line can bring a soldier into the fifth row above it.
:::

It is hard to believe how narrow this is. The infinite army would weigh exactly $1$. One row less, and the weight would have nothing against it.

The weight here is a linear measurement of the armies. But this time it was not zero at everything that is allowed. It was enough that nothing allowed makes it *larger*. An argument with a measurement always has the same two parts. One part is true of each single step, and is checked once. The other compares the beginning and the end. Of all the ways between them, of which there are endlessly many, one need not know anything.

:::answer 1
**What do the linear measurements of a space know about it?** You have used them against bars, coins and soldiers. When does their silence prove something, and when does it not?
:::

# Stripes
@ What does a measurement look like?

An arrow in the plane one can draw. How does one draw a linear measurement of the arrows, for instance $f(x, y) = x + 2y$?

Draw all places where $f$ is $0$, then all where it is $1$, where it is $2$, and so on. These are parallel straight lines at equal distances. The measurement is the whole pattern of stripes. And one reads the value at an arrow by laying its foot on the line $0$ and *counting how many lines it crosses*.

:::piece stripes
:::

*Pull the tip of the arrow, or pull the line on which the measurement is $1$.* If the arrow becomes twice as long, it crosses twice as many lines. If the measurement is doubled, the stripes move closer together. An arrow that runs along the stripes crosses none.

:::try samestripes
Two linear measurements $f$ and $g$ of a space, both not zero everywhere, are $0$ at the same vectors. Show that $g = cf$ with a number $c$. What does this say about the stripes?
+++ A hint
Choose a vector $u$ with $f(u) = 1$. What is $f$ at $v - f(v)\,u$?
+++ Ours
We have $f(v - f(v)\,u) = f(v) - f(v) = 0$. So $g$ is $0$ there as well, and $g(v) = f(v)\,g(u)$. This is $cf(v)$ with $c = g(u)$.

So a measurement is known, apart from a factor, if one knows its line through the origin (in space its plane). The factor says how close the stripes are.
:::

## Arrows and stripes are not the same

In a book one often reads that the measurement $x + 2y$ "is" the arrow $(1, 2)$, because it is steepest in this direction. It stands perpendicular on the stripes. In the piece you can stretch the paper. All arrows and all stripes go with it, and each arrow still crosses as many lines as before. But the thin arrow, which stood perpendicular on the stripes, no longer does so.

:::try steep
Somebody measures a hill. Its height above the starting point is $f(x, y) = x + 2y$, where $x$ goes to the east and $y$ to the north. All lengths are given in kilometres and the height in metres. Somebody else gives the lengths to the east in kilometres and those to the north in units of ten kilometres, and believes that the coordinates are ordinary ones. In which direction do the two of them suppose that it is steepest?
+++ Ours
With the first coordinates it is the direction $(1, 2)$. In the second coordinates, $y = 10y'$, the same height is $x + 20y'$. Whoever takes $x$ and $y'$ for ordinary coordinates believes that it is steepest in the direction $(1, 20)$, that is $x = 1$ and $y' = 20$. In truth this is the direction $(1, 200)$, almost straight to the north. The first one goes clearly more to the east.

The height itself, $f$, is the same for both, and both find the right height at each place. "Steepest" is a question about lengths and angles, and $f$ says nothing about these.
:::

This is not a joke for surveyors. Many calculating programs look for the lowest point of something by going again and again a small step in the direction in which it falls most steeply. Among them are the ones that teach machines. The numbers they turn are of very different kinds, and nobody knows what "equally long" should mean for them. Therefore the way that they take depends on the units. The measurement does not. The arrow that one makes of it does.

One notices the difference when one changes the units. If one gives an amount in grams instead of kilograms, the number becomes a thousand times larger. The price per unit becomes a thousand times *smaller*. Baskets and prices go in opposite directions, and so what one pays remains the same.

:::try opposite
Let $b_1, \dots, b_n$ be a basis of a space, $n \geq 1$, and let $b_i^*$ be the measurement that reads off the coordinate number $i$. Replace $b_1$ by $b_1 + b_2$, if $n \ge 2$, and leave all other $b_i$ alone. Which of the measurements $b_i^*$ change?
+++ A hint
Write $v = x_1b_1 + x_2b_2 + \cdots$ in the new basis.
+++ Ours
We have $x_1b_1 + x_2b_2 = x_1(b_1 + b_2) + (x_2 - x_1)b_2$. So the first coordinate is the same as before, although the first basis vector has changed. And the second coordinate is now $x_2 - x_1$, although the second basis vector has remained. So $b_2^*$ changes, and becomes $b_2^* - b_1^*$.
:::

So the name $b_1^*$ is misleading. This measurement does not belong to $b_1$ alone. It belongs to the whole basis. *There is no way to make a measurement out of a single vector* without choosing something more, a basis or a notion of the right angle.

:::read R:dev.lin.dual.basis.three-heights | Which measurements read off the coordinates?
There you find three measurements of a parabola that form a basis, and the parabolas that belong to them.
:::

# One point for a whole plate
@ How few places are enough to know an average?

Cut any shape out of cardboard, and put it on the tip of a pencil. There is one point at which it stays in balance. This is remarkable. The shape may have bays and holes. The weight is spread over endlessly many places. And for the question of balance it is as if all of it were in one point.

Why is there such a point? Look at the functions of the form $a + bx + cy$ on the plane. They form a space $L$ with three dimensions. The *average over the plate* is a linear measurement of this space. And each *point* $P$ is one as well: it sends the function $g$ to its value $g(P)$.

:::try centre
Let $A$ be a linear measurement of $L$ with $A(1) = 1$. Show that there is exactly one point $P$ with $A(g) = g(P)$ for all $g$ in $L$.
+++ Ours
The functions $1, x, y$ are a basis of $L$. So $A$ is known if one knows $A(1) = 1$, $A(x)$ and $A(y)$. The measurement "value at $P$" has at these three the values $1$ and the two coordinates of $P$. So it is the same as $A$ exactly for $P = (A(x), A(y))$.
:::

So the centre of gravity exists because of a dimension, and not because of mechanics. The average of the height, of the temperature on a plate that is warmer towards one side, of the distance from a wall on one side of it: all this one can read at a single point, as long as the function has the form $a + bx + cy$.

What if the function is of degree $2$? For a disc and the function $x^2 + y^2$ the centre says $0$. The average is certainly larger. One point is not enough. How many are?

:::piece plate
:::

*Pull the three points, until their averages agree with those of the disc.* There are five functions to be served, $x$, $y$, $x^2$, $xy$ and $y^2$. The disc has the radius $1$. Three points have six coordinates. So it looks as if there were still some freedom left.

:::try threepoints
Show: if three points form a triangle with equal sides on the circle with the radius $\frac1{\sqrt2}$ around the centre of the disc, then for every polynomial of degree at most $2$ the average over the three points is the average over the disc.
+++ A hint
The average of $x^2 + y^2$ over the disc is $\frac1\pi\int_0^1 r^2 \cdot 2\pi r\,dr$. And why are the averages of $x^2$ and $y^2$ equal, and that of $xy$ zero?
+++ Another hint
For the triangle one can turn everything by $120$ degrees. The functions $x^2 - y^2$ and $2xy$ are the coordinates of the arrow with the angle $2\varphi$ and the length $r^2$.
+++ Ours
*The disc.* The average of $x^2 + y^2$ is $2\int_0^1 r^3\,dr = \frac12$. If one exchanges $x$ and $y$ the disc remains the same, so $x^2$ and $y^2$ both have the average $\frac14$. If one changes the sign of $x$, it remains the same too, so $x$ and $xy$ have the average $0$, and in the same way $y$.

*The triangle.* The centre of gravity of the three points is the centre, so $x$ and $y$ have the average $0$. Each point has $x^2 + y^2 = \frac12$. The arrows $(x^2 - y^2, 2xy)$ of the three points have the length $\frac12$ and twice the angle. If the three angles are $\alpha, \alpha + 120°, \alpha + 240°$, twice the angles are $2\alpha$, $2\alpha + 240°$, $2\alpha + 480°$, and these are again three directions that divide the circle equally. So their sum is $0$. Therefore $x^2$ and $y^2$ have the average $\frac14$, and $xy$ has the average $0$.

So the two averages agree at $1, x, y, x^2, xy, y^2$, and these are a basis of the polynomials of degree at most $2$.
:::

:::try twopoints
Show that two points are not enough, even if one may give them different weights, that is, if one takes $w_1g(P_1) + w_2g(P_2)$ with any two numbers $w_1, w_2$.
+++ A hint
Find a polynomial of degree $2$ that is zero at both points and nowhere negative.
+++ Ours
Let $l = 0$ be the equation of a straight line through $P_1$ and $P_2$. Then $l^2$ has the degree $2$ and is zero at both points, so the weighted sum is $0$. But the average of $l^2$ over the disc is positive, because $l^2$ is positive outside a line.
:::

This is a trade in which one can become rich. To measure the average of a function over a disc one would have to know it at endlessly many places. If it is approximately a polynomial of degree $2$, three places are enough. Computers calculate areas, volumes and forces in this way.

:::try enough
Let $F$ be a space of functions on some set $X$, with a finite dimension $N \geq 1$. Show that there are $N$ points $P_1, \dots, P_N$ in $X$ so that *every* linear measurement of $F$ is a sum of multiples of the values at these points.
+++ A hint
Consider all measurements "value at $P$" for all points $P$ of $X$. If they did not span all of $F^*$, what would the law "Either a way or a reason" say, applied to the space $F^*$?
+++ Another hint
One needs: every linear measurement $\Phi$ of $F^*$ is of the form $\Phi(f) = f(g)$ with one $g$ in $F$. Count dimensions.
+++ Ours
*Measurements of measurements.* Each $g$ in $F$ gives a linear measurement of $F^*$, namely $f \mapsto f(g)$. The map from $F$ to $(F^*)^*$ that arises in this way is linear and sends only $0$ to $0$, since for each $g \neq 0$ there is an $f$ with $f(g) = 1$. A space with a basis of $N$ members has a dual space with the dimension $N$, because one may choose the values on the basis. So $F$, $F^*$ and $(F^*)^*$ have the same dimension, and the map reaches everything.

*The points.* Let $W$ be the subspace of $F^*$ that is spanned by the values at all points. If it were not everything, there would be a measurement $\Phi \neq 0$ of $F^*$ that is $0$ on $W$. It has the form $\Phi(f) = f(g)$ with $g \ne 0$. So $g(P) = 0$ for all points $P$, and then $g$ is the zero function. This is a contradiction. So the values at the points span $F^*$, and one can choose a basis from them. It has $N$ members.
:::

In the proof something has happened that one could easily overlook. A function $g$ is asked by the measurements what value it has. But one can also say that $g$ *asks the measurements*. The one who is measured and the one who measures have changed places. In finite dimension the measurements of the measurements are nothing new. They are the old things, seen from the other side. And this time nobody had to choose a basis.

:::read R:dev.lin.dual.second.baskets-and-prices | Why does only the second dual come for free?
There the difference between "of the same size" and "the same" is explained with baskets and prices.
:::

# A measurement that counts
@ How many ways are there to seat four guests?

Four guests come to a restaurant. They may all sit at one table, or each alone, or in any other groups. The tables are all alike, and it only matters who sits with whom. How many possibilities are there?

:::piece guests
:::

*Press a guest to move them to another table.* The possibilities that you have found are collected. Do you find all of them?

The numbers of these possibilities for $0, 1, 2, 3, \dots$ guests are called Bell numbers. They begin with $1, 1, 2, 5, 15, 52, 203$. There seems to be no simple rule in them. But there is a linear measurement that explains them. Gian-Carlo Rota found this view in 1964.

:::try colour
If each guest gets one of $x$ hats of different colours, there are $x^n$ ways to distribute them among $n$ guests. Sort them by who has the same colour as whom. Conclude that
$$x^n = \sum_{\text{seatings}} x(x-1)(x-2)\cdots(x - k + 1) ,$$
where $k$ is the number of occupied tables in the seating, and the sum is taken over all seatings of $n$ guests.
+++ Ours
Those who have the same colour sit at the same table. If the seating has $k$ tables, the first table can choose among $x$ colours, the second one among $x - 1$, and so on. So exactly $x(x-1)\cdots(x-k+1)$ distributions of hats belong to it.

This holds for each whole $x \geq 0$. Both sides are polynomials in $x$, and two polynomials that agree at infinitely many places are equal.
:::

Write $(x)_k$ for the product $x(x-1)\cdots(x-k+1)$, with $(x)_0 = 1$. These polynomials have the degrees $0, 1, 2, \dots$, so they are a basis of all polynomials. And now comes the idea. *Let $L$ be the linear measurement of polynomials that has the value $1$ at each $(x)_k$.* One may demand that, because it is a basis. If one applies $L$ to the formula with the hats, each seating contributes $1$. So
$$L(x^n) = \text{the number of seatings of $n$ guests} .$$
Let us call it $B_n$. The measurement $L$ knows all these numbers. What else does it know?

:::try recursion
Show that $L\bigl(x\,p(x - 1)\bigr) = L\bigl(p(x)\bigr)$ for every polynomial $p$. Conclude, for $n \geq 0$,
$$B_{n+1} = \sum_{k=0}^n \binom nk B_k .$$
+++ A hint
Both sides of the first formula are linear in $p$. For which $p$ is it enough to check it?
+++ Another hint
For the second formula choose $p$ so that $p(x - 1) = x^n$.
+++ Ours
It is enough to check it for $p = (x)_k$. There $x\,p(x-1) = x(x-1)(x-2)\cdots(x-k) = (x)_{k+1}$, and $L$ has the value $1$ at both.

Now let $p(x) = (x+1)^n$. Then $x\,p(x-1) = x^{n+1}$. So $B_{n+1} = L\bigl((x+1)^n\bigr) = \sum\binom nk L(x^k)$.
:::

:::law The measurement of the seatings
Let $L$ be the linear measurement of polynomials with $L\bigl(x(x-1)\cdots(x-k+1)\bigr) = 1$ for all $k \geq 0$. Then $L(x^n)$ is the number of ways to divide $n$ things into groups, and for every polynomial $p$
$$L(p) = \frac1e\sum_{j=0}^\infty \frac{p(j)}{j!} .$$
:::

:::try dobinski
Prove the formula with the infinite sum. What does it say for $p = x^n$?
+++ A hint
The right side is linear in $p$ too. (Why does the sum converge?) So it is again enough to check a basis.
+++ Ours
The sum converges for every polynomial, since $j!$ grows much faster than every power of $j$. The right side is a linear measurement. At $(x)_k$ the terms with $j < k$ are $0$, and for $j \geq k$ we have $\frac{(j)_k}{j!} = \frac1{(j-k)!}$. So the sum is $\sum_{i \geq 0}\frac1{i!} = e$, and the right side has the value $1$. Two linear measurements that agree on a basis are the same.

So the number of seatings of $n$ guests is $\frac1e\left(\frac{0^n}{0!} + \frac{1^n}{1!} + \frac{2^n}{2!} + \frac{3^n}{3!} + \cdots\right)$ (with $0^0 = 1$).
:::

Look at this for $n = 4$. Endlessly many fractions, divided by the number $e = 2.718\dots$, have exactly the sum $15$. To see this directly would be hard. The linear measurement knows that one need only look at it in the right basis.

:::try hats
$n$ guests have given up their hats, and get them back at random. In $D_n$ of the $n!$ possible ways nobody gets their own hat. Let $M$ be the linear measurement of polynomials with $M(x^n) = n!$ for all $n \geq 0$. Show that $D_n = M\bigl((x-1)^n\bigr)$.
+++ A hint
Let $G$ be the linear measurement with $G(x^n) = D_n$. Sort all ways by the guests who get their own hat, and express $n!$ by $G$.
+++ Ours
If exactly $n - k$ guests get their own hat, the other $k$ get none of their own. There are $\binom nk$ ways to choose these $k$. So
$$n! = \sum_{k=0}^n\binom nk D_k = G\bigl((x+1)^n\bigr) .$$
So $M(x^n) = G\bigl((x+1)^n\bigr)$ for all $n$, and as both sides are linear, $M\bigl(p(x)\bigr) = G\bigl(p(x+1)\bigr)$ for every polynomial $p$. Take $p(x) = (x-1)^n$. Then the right side is $G(x^n) = D_n$.
:::

With $\int_0^\infty x^ne^{-x}\,dx = n!$ one can say this as $D_n = \int_0^\infty (x-1)^ne^{-x}\,dx$. For $n = 3$ it is $6 - 3 \cdot 2 + 3 \cdot 1 - 1 = 2$. That is right: with three guests the hats can only go round in a circle, to the left or to the right.

:::answer 2
**What do the linear measurements of a space know about it?** You have seen measurements that forbid, measurements that replace a plate by a point, and measurements that count. How do you get a measurement if you need one?
:::

# Too many measurements
@ What if the space has no end?

Look at the lists of numbers $(a_0, a_1, a_2, \dots)$ in which only finitely many entries are not $0$. One can think of a shopping list in a shop with endlessly many goods.

:::try everylist
Which linear measurements has this space? Give one that is not a sum of finitely many multiples of the measurements $a_0, a_1, a_2, \dots$
+++ Ours
The lists $e_i$ with a single $1$ are a basis. So one may choose the prices $f(e_i)$ in any way. *Every* endless list of prices is allowed, even without a rule, since a shopping list has an end.

The sum of all entries, with the price $1$ for each thing, is a linear measurement. A sum of finitely many multiples of single entries does not see the entries far away, so it is a different one.
:::

So here the space of the measurements is much larger than the space itself. One can continue: the measurements of the measurements are still more. Some of them come from shopping lists. Others do not, for instance one that is $0$ at every $a_i$ and $1$ at the sum of all. By the law there is one like that, for the sum is no combination of the $a_i$. (That the law holds in such large spaces needs the axiom of choice, and nobody can say what such a measurement gives in every case.)

But the new ones do not come far. They cannot be told apart from the old ones by looking finitely often.

:::try finitelooks
Let $V$ be any space, let $\Phi$ be a linear measurement of $V^*$, and let $f_1, \dots, f_n$ be finitely many linear measurements of $V$. Show that there is a vector $v$ in $V$ with $f_i(v) = \Phi(f_i)$ for all $i$.
+++ A hint
Consider the lists $(f_1(v), \dots, f_n(v))$ for all $v$ in $V$. If $(\Phi(f_1), \dots, \Phi(f_n))$ is not among them, something objects.
+++ Ours
The lists $(f_1(v), \dots, f_n(v))$ form a subspace $U$ of the space of the lists with $n$ entries. Suppose that $u = (\Phi(f_1), \dots, \Phi(f_n))$ is not in $U$. Then by the law there are numbers $c_1, \dots, c_n$, the prices of the $n$ places, with $c_1f_1(v) + \dots + c_nf_n(v) = 0$ for all $v$ and $c_1\Phi(f_1) + \dots + c_n\Phi(f_n) = 1$.

The first says that the measurement $c_1f_1 + \dots + c_nf_n$ is zero. But then $\Phi$ gives $0$ for it, and the second would be $0 = 1$.
:::

So whoever asks a stranger from $(V^*)^*$ only finitely many questions gets answers that an honest vector could have given too. The strangers are places at the edge, to which the vectors come as near as one likes.

One can also go astray in the other direction. In finite dimension it is enough to know that some measurements tell all vectors apart. Then they span everything. With endless dimension [this is false](A:lin.dual.false-closed): the single entries $a_0, a_1, \dots$ tell all lists apart, but the sum of all entries is no combination of them.

## With whole numbers it is the other way round

Now let the entries be whole numbers, and allow *all* endless lists. What are the maps $f$ from these lists to the whole numbers with $f(a + b) = f(a) + f(b)$? One will expect a jungle. There are far more lists than before, and nobody can write down a basis.

:::try specker
Show: if $f(e_i) = 0$ for every $i$, then $f = 0$. So $f$ is known completely if one knows its values at the lists $e_i$.
+++ A hint
If an endless list has nothing but zeros in the first $n$ places and after that nothing but multiples of $2^n$, what can one say about its $f$?
+++ Another hint
Every whole number is of the form $2^ia + 3^ib$ with whole $a$ and $b$.
+++ Ours
First, let $x = (a_0, 2a_1, 4a_2, 8a_3, \dots)$ with whole $a_i$. Take away the first $n$ entries. This changes $f$ by $a_0f(e_0) + \dots + 2^{n-1}a_{n-1}f(e_{n-1}) = 0$. What remains is $2^n$ times a list of whole numbers. So $f(x)$ is divisible by $2^n$, and this for every $n$. So $f(x) = 0$. In the same way $f(y) = 0$ for $y = (b_0, 3b_1, 9b_2, \dots)$.

As $2^i$ and $3^i$ have no common divisor except $1$, every whole number is $2^ia + 3^ib$. So every list is the sum of an $x$ and a $y$, and $f$ is $0$ at it.
:::

:::try finitely
Show further that $f(e_i) \neq 0$ for only finitely many $i$.
+++ A hint
Suppose that there are infinitely many, and leave out all other places. Look at the lists whose entry number $k$ is either $0$ or $2^{n_k}$, where the numbers $n_k$ grow very fast. How many such lists are there, and how many values does $f$ have?
+++ Ours
Suppose that $f(e_i) \neq 0$ for infinitely many $i$. We look only at lists that are $0$ at all other places, and number these places anew by $0, 1, 2, \dots$ Choose $n_0 = 0$ and then $n_{k+1} > n_k$ so large that $2^{n_{k+1} - n_k} > |f(e_k)|$.

For each choice of a subset of the places take the list that has the entry $2^{n_k}$ at the chosen places $k$ and $0$ at the others. There are more such lists than whole numbers, because the subsets of an endless list of places do not fit on a list. So two different ones have the same $f$. Let $d$ be their difference, and $j$ the first place where it is not $0$. The entry there is $\pm2^{n_j}$, and all later ones are multiples of $2^{n_{j+1}}$. So
$$0 = f(d) = \pm2^{n_j}f(e_j) + 2^{n_{j+1}}f(d')$$
with a list $d'$ of whole numbers. Therefore $2^{n_{j+1} - n_j}$ divides $f(e_j)$. But $f(e_j)$ is not $0$ and is smaller than that, apart from the sign. This is a contradiction.
:::

:::law Whole measurements of endless lists
Every map $f$ from the endless lists of whole numbers to the whole numbers with $f(a + b) = f(a) + f(b)$ has the form $f(a) = c_0a_0 + c_1a_1 + \dots + c_na_n$, with finitely many whole numbers $c_i$.
:::

So no jungle at all. For the lists with an end every endless price list is allowed, and for the endless lists only price lists with an end. With whole numbers the two form a pair in which each is exactly the space of the measurements of the other. With real numbers it is not like that. There one can divide without end, and the proof collapses at its first step. Ernst Specker found this in 1950.

# Your turn
@ Which measurement would you choose?

In each of these problems a good weight does nearly all of the work.

## Four problems

:::piece clones
:::

:::try clones
**The prison.** In the first cell of the corner of an endless board stands a clone, and one in each of the two neighbouring cells, to the right of it and above it. These three cells are the prison. A move: a clone disappears, and in its place two new ones appear, one in the cell to the right of it and one in the cell above it. Both cells must have been empty. Can all clones leave the prison?
+++ A hint
Give weights to the cells so that no move changes the weight of all clones.
+++ Another hint
How much does the whole board weigh, and how much does the prison weigh?
+++ Ours
No. Number the cells by $(x, y)$ with $x, y = 0, 1, 2, \dots$, and give the cell $(x,y)$ the weight $\frac1{2^{x+y}}$. The two new clones weigh half as much each as the old one. So the weight never changes. At the beginning it is $1 + \frac12 + \frac12 = 2$.

The whole board weighs $(1 + \frac12 + \frac14 + \cdots)^2 = 4$. So the cells outside the prison weigh $4 - 2 = 2$ together. If after finitely many moves all clones were outside, they would weigh $2$, and so they would have to fill *all* cells there. But there are only finitely many of them.
:::

:::try hole
**The hole.** From a board with $8$ rows and $8$ columns one cell has been cut out. The rest can be covered with bars of $3$ cells. Where can the hole be?
+++ A hint
Number rows and columns from $0$ to $7$, and count how many cells have (row + column) with the remainder $0$, $1$ and $2$ on division by $3$.
+++ Another hint
Do the same with (row $-$ column).
+++ Ours
Each bar covers each of the three remainders of $r + c$ once, where $r$ is the row and $c$ the column. On the whole board the remainders $0, 1, 2$ occur $21$, $22$ and $21$ times. So the hole has $r + c$ with the remainder $1$. If one mirrors the board, $c$ becomes $7 - c$. So also $r + 7 - c$ has the remainder $1$, and $r - c$ has the remainder $0$. Then $2r = (r + c) + (r - c)$ has the remainder $1$, so $r$ has the remainder $2$, and $c$ has it too. This leaves only the four cells with $r$ and $c$ in $\{2, 5\}$.

It does work there. For the hole in $(2, 2)$ cut off the last three columns, which consist of lying bars, and from the rest the last three rows, which consist of standing bars. There remains a board with $5$ rows and columns and a hole in the middle. Round the hole four rectangles of $2 \times 3$ cells fit like the sails of a windmill, and each consists of two bars. The other three cases are mirror images.
:::

:::try polygon
**A ring of thermometers.** At the corners of a regular polygon with $n \geq 3$ corners on a circle hang thermometers. Show: if the temperature is a polynomial in $x$ and $y$ of degree less than $n$, then the average of the $n$ thermometers is exactly the average over the whole circle.
+++ A hint
It is enough to check a basis. With $z = x + iy$ and $\bar z = x - iy$ every polynomial in $x$ and $y$ of degree less than $n$ is a sum of multiples of $z^a\bar z^b$ with $a + b < n$.
+++ Ours
Let the circle have the radius $R$ and its middle at the origin. (If one shifts the origin, the degree does not change.) On the circle $z = Re^{i\varphi}$, so $z^a\bar z^b = R^{a+b}e^{i(a-b)\varphi}$. For $a = b$ this is constant, and both averages agree. For $a \neq b$ the average over the circle is $0$. The average over the corners $\varphi = \alpha + \frac{2\pi j}n$ with $j = 0, \dots, n-1$ is $R^{a+b}e^{i(a-b)\alpha}$ times the average of the numbers $\omega^j$ with $\omega = e^{2\pi i(a-b)/n}$. As $0 < |a - b| \leq a + b < n$, we have $\omega \neq 1$, but $\omega^n = 1$. So $\sum\omega^j = \frac{\omega^n - 1}{\omega - 1} = 0$.

The averages are linear measurements, now with complex values, and they agree on all $z^a\bar z^b$ with $a + b < n$. So they agree.
:::

:::try nomean
**No fair average.** Somebody looks for an "average of a polynomial over all real numbers". It shall be a linear measurement $A$ of the real polynomials. And it shall not matter where one puts the origin: $A(p(x+1)) = A(p(x))$. Show that only $A = 0$ is possible.
+++ A hint
$A$ is zero at all polynomials of the form $p(x+1) - p(x)$. Which polynomials have this form?
+++ Ours
All of them. The map $D$ with $D(p) = p(x+1) - p(x)$ goes from the polynomials of degree at most $d + 1$ to those of degree at most $d$. It sends only the constant ones to $0$: if $p(x+1) = p(x)$, then $p - p(0)$ has the zeros $0, 1, 2, \dots$ So the dimension of what is reached is $(d + 2) - 1 = d + 1$, and that is everything.

So $A$ is zero at all polynomials.
:::

## Still open

**Plus and minus.** Divide $n$ guests into groups in all possible ways, and count a seating with an even number of tables as $+1$ and one with an odd number as $-1$. The sum is $L'(x^n)$, if $L'$ is the linear measurement with $L'\bigl((x)_k\bigr) = (-1)^k$. For $n = 0, 1, 2, \dots$ it is $1, -1, 0, 1, 1, -2, -9, -9, 50, \dots$ So it is $0$ for two guests. Herbert Wilf conjectured that it is never $0$ again. It is known that there is at most one other such $n$. Whether there is one nobody knows.

**The fewest points.** Three points are enough to know the average over a disc for all polynomials of degree $2$. How many points, with weights that one may choose, does one need for all polynomials of degree at most $d$ over a disc, a square or a cube? For small degrees one knows it. In general there are bounds from above and from below, and the exact number is not known.

:::answer 3
**What do the linear measurements of a space know about it?** Answer for the last time. Say what their silence proves, what one can calculate with them, and what they need in order to know everything.
:::

:::ours
**Our answer.** They know the whole space. If a vector cannot be combined from given ones, there is a measurement that is zero at all of these and not at the vector. So for each question "can $v$ be made of these?" there is either a way or a reason, and both can be checked quickly. If one asks for more, namely that the numbers in front be positive or whole, then silence proves less. For whole numbers one has to measure with clocks too, and for real tilings even that is not enough.

One gets a measurement by prescribing its values on a basis. So one can cut it to measure: a weight that no bar notices, a weight that no jump of a soldier can increase, or one that has the value $1$ at suitable polynomials and therefore counts seatings. Two measurements that agree on a basis are the same. Therefore an average over a disc can be replaced by three points, and a whole number by an infinite sum.

The measurements form a space themselves. In finite dimension it has the same size, but there is no way to make a measurement from a single vector without choosing a basis or a right angle. An arrow and a pattern of stripes behave differently if one stretches the paper. Only the measurements of the measurements lead back to the vectors by themselves. In infinite dimension they lead further, to things that cannot be told apart from vectors by finitely many questions.
:::

:::found
- Why a board can be covered with bars of $k$ cells only if $k$ divides one of its sides
- That a combination with any numbers in front exists exactly if no weight objects, and what one needs for whole numbers
- Why no soldier reaches the fifth row
- That linear measurements are stripes, and why "steepest" depends on the units
- Why every plate has a centre of gravity, and how three points replace a disc for all polynomials of degree $2$
- A linear measurement that knows the number of all seatings
- That all whole measurements of endless lists of whole numbers look at finitely many places only
:::
