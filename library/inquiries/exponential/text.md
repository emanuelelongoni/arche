title: So many small steps
question: What does it mean to take the exponential of an operator?
design: exponential
needs: matrices, linear maps, eigenvalues, determinant, complex numbers, derivative and integral, limits and series, differential equations
colour: #8a0f3c
form: chapters

# Four dogs
@ What becomes of very many very small steps?

Four dogs sit at the corners of a square field. At the same moment each begins to run straight towards the next one, the first to the second, the second to the third, the third to the fourth and the fourth to the first. All run equally fast, and each always runs to where the next dog is at this moment. How far does each dog run until they meet?

:::piece dogs
:::

Let us first be content with steps. In each step every dog goes a small part $\varepsilon$ of the way to the place where the next one stands now. *Take steps of different sizes.* *What kind of figure do the dogs form after each step? And what changes if the steps become small?*

By symmetry the four dogs always form a square with the same centre. So it is enough to follow one. Let its place be a complex number $z$, counted from the centre. The next dog, counted against the clock, is at $iz$. So the way to it is $iz - z = (i - 1)z$, and one step leads from $z$ to
$$z + \varepsilon(i - 1)z = \bigl(1 + \varepsilon(i - 1)\bigr)z .$$

:::try ofsteps
After $n$ steps of the size $\varepsilon = \frac tn$ the dog is at $\bigl(1 + \frac tn(i - 1)\bigr)^nz$. What does this tend to for $n \to \infty$? Describe the way of the dog.
+++ A hint
You may use that $\bigl(1 + \frac wn\bigr)^n$ tends to $e^w$ also for complex $w$.
+++ Ours
It tends to $e^{(i-1)t}z = e^{-t}(\cos t + i\sin t)\,z$. So at the time $t$ the distance from the centre has shrunk by the factor $e^{-t}$, and the dog has turned by the angle $t$ about the centre. Its way is a spiral that comes as near to the centre as one likes and winds round it without end.
:::

Our clock is not the one on the dogs' wrists, if they had wrists. In one unit of our time a dog would cover the distance that separates it from the next dog, and this distance gets smaller. So on our clock the dogs become slower and slower. But the *way* is the same as at constant speed, for at each place the direction is the same.

:::try howfar
How long is the way of each dog, if the side of the field is $1$? And how many times does it go round the centre?
+++ A hint
At the time $t$ the speed on our clock is the distance to the next dog.
+++ Ours
At the time $t$ the square has the side $e^{-t}$, and this is the speed. So the whole way is $\int_0^\infty e^{-t}\,dt = 1$. Each dog runs as far as if its neighbour had waited.

One can see why: the neighbour always runs at a right angle to the line between the two, so its running neither lengthens nor shortens the distance.

It turns by the angle $t$, and $t$ grows without end. So it goes round infinitely often, on a way of the length $1$. A real dog with a length of its own will not manage this.
:::

:::try moredogs
Now let $n \ge 3$ dogs start from the corners of a regular polygon with $n$ corners and the side $1$. Show that each runs the distance $\frac1{1 - \cos\frac{2\pi}n}$. What is it for three dogs, and what for six?
+++ A hint
In place of $i$ there is now $\zeta = \cos\frac{2\pi}n + i\sin\frac{2\pi}n$.
+++ Ours
The dog is at $e^{(\zeta - 1)t}z$. The real part of $\zeta - 1$ is $-c$ with $c = 1 - \cos\frac{2\pi}n$. So the polygon shrinks by $e^{-ct}$, and its side is the speed. The way is $\int_0^\infty e^{-ct}\,dt = \frac1c$.

For three dogs the cosine is $-\frac12$, and each runs $\frac23$. For six it is $\frac12$, and each runs $2$.
:::

So far $e^w$ was the exponential of a number. But the dogs had another rule in common that has nothing to do with complex numbers: *what one does in a small step is $1$ plus a small multiple of a fixed operator.* Let $A$ be any operator on a space of finite dimension, written as a table of numbers. One small step is $1 + \frac1nA$, and $n$ such steps are
$$\Bigl(1 + \frac1nA\Bigr)^n .$$

:::law Tiny steps
For each square table $A$ of real or complex numbers the tables $\bigl(1 + \frac1nA\bigr)^n$ tend to
$$e^A = 1 + A + \frac{A^2}2 + \frac{A^3}{6} + \dots + \frac{A^k}{k!} + \dots ,$$
entry by entry, and this series converges.
:::

:::try dominated
Prove it.
+++ A hint
Multiply the power out. What stands before $A^k$?
+++ Another hint
Let all entries of $A$ have absolute values at most $a$, and let $A$ have $m$ rows. How large can the entries of $A^k$ be?
+++ Ours
As $1$ and $A$ commute, the binomial theorem gives $\bigl(1 + \frac1nA\bigr)^n = \sum_{k=0}^nq_{n,k}\frac{A^k}{k!}$ with
$$q_{n,k} = \frac{n(n-1)\cdots(n-k+1)}{n^k} = \Bigl(1 - \frac1n\Bigr)\cdots\Bigl(1 - \frac{k-1}n\Bigr) .$$
This is a number between $0$ and $1$ that tends to $1$ for a fixed $k$ and growing $n$.

Each entry of $A^k$ has for $k \ge 1$ at most the absolute value $m^{k-1}a^k \le (ma)^k$. The numbers $\frac{(ma)^k}{k!}$ have a finite sum. So the series converges. For a given small $\delta$ choose $K$ so large that the sum over $k > K$ of these numbers is less than $\delta$. From these $k$ the difference between $e^A$ and the power gets less than $\delta$ in each entry, for every $n$. And the finitely many terms with $k \le K$ differ as little as one likes if $n$ is large.
:::

So *to take the exponential of $A$ means to follow $A$ for one unit of time, in so many small steps that one no longer notices them.* If one follows it for the time $t$, one gets $e^{tA}$. What moves in this way, $x(t) = e^{tA}x(0)$, is [the only motion](A:ana.ode.exponential) with
$$x^\prime(t) = Ax(t)$$
that begins at $x(0)$. Each further step begins where the last has ended, so $e^{(s+t)A} = e^{sA}e^{tA}$.

:::try areas
Show from the tiny steps that [$\det e^A = e^{a + d}$](A:ana.ode.determinant) for $A = \begin{pmatrix} a & b\\ c & d\end{pmatrix}$. What does it mean for the field between the dogs?
+++ A hint
Calculate $\det\bigl(1 + \frac1nA\bigr)$.
+++ Ours
$\det\bigl(1 + \frac1nA\bigr) = 1 + \frac{a+d}n + \frac{ad - bc}{n^2}$. The $n$th power of it tends to $e^{a+d}$, because $n$ times what is added to $1$ tends to $a + d$. And the determinant of the limit is the limit of the determinants. So $b$ and $c$ do not matter for the areas.

For the dogs $A$ is the multiplication by $i - 1$, which has the table $\begin{pmatrix} -1 & -1\\ 1 & -1\end{pmatrix}$. So the areas shrink by $e^{-2t}$.
:::

:::answer 0
A first answer. **What does it mean to take the exponential of an operator?**
:::

:::read R:dev.ana.ode.exponential.ball-on-the-ice | How is a linear law of change solved?
There one finds $e^{tA}$ without any limit, by splitting the space.
:::

:::found
- Very many very small steps with the same operator give its exponential
- Each of the four dogs runs exactly one side of the field
- $e^{tA}$ follows the law $x^\prime = Ax$ for the time $t$, and areas are multiplied by $e^{t}$ to the power of the sum of the diagonal
:::

# A circle from two pushes
@ How does one draw a circle without knowing one?

A computer of the sixties is to draw a circle on its screen, and it can hardly do more than add. The law of turning is $x^\prime = -y$ and $y^\prime = x$. So one takes a small number $\varepsilon$ and repeats: make $x$ smaller by $\varepsilon y$, and make $y$ larger by $\varepsilon x$.

:::piece circle
:::

There are two ways to read this. Either one calculates both new numbers from the old ones. Or one first changes $x$ and then uses the *new* $x$ for $y$. The second was found by accident, when Marvin Minsky wanted to save a place in the memory. It stands among the tricks that the laboratory for artificial intelligence of MIT [collected in 1972](https://www.inwap.com/pdp10/hbaker/hakmem/hacks.html). *Try both, also with large $\varepsilon$.* *Which one closes?*

:::try spiralout
Why does the first way never close, however small $\varepsilon$ is? By how much has the radius grown after about one turn, if $\varepsilon = 0.1$?
+++ A hint
How does one step change $x^2 + y^2$?
+++ Ours
$(x - \varepsilon y)^2 + (y + \varepsilon x)^2 = (1 + \varepsilon^2)(x^2 + y^2)$. So in each step the radius is multiplied by $\sqrt{1 + \varepsilon^2}$, and it grows for ever. One turn takes about $\frac{2\pi}\varepsilon \approx 63$ steps, and $1.01^{63/2} \approx 1.37$. The circle has grown by more than a third.
:::

In the second way a step consists of two pushes. First all points are pushed sideways, by the table $P = \begin{pmatrix} 1 & -\varepsilon\\ 0 & 1\end{pmatrix}$, and then upwards, by $Q = \begin{pmatrix} 1 & 0\\ \varepsilon & 1\end{pmatrix}$. Each of them keeps all areas.

:::law The two pushes
For $0 < \varepsilon < 2$ the points $(x, y)$, $QP(x, y)$, $(QP)^2(x, y)$, and so on, all lie on one ellipse $x^2 - \varepsilon xy + y^2 = c$. There is a linear change of coordinates after which $QP$ is the turn by the angle $\vartheta$ between $0$ and $\pi$ with $\sin\frac\vartheta2 = \frac\varepsilon2$.
:::

:::try ellipse
Prove it. After how many steps is one back at the beginning for $\varepsilon = 1$? And for $\varepsilon = \sqrt2$?
+++ A hint
$QP = \begin{pmatrix} 1 & -\varepsilon\\ \varepsilon & 1 - \varepsilon^2\end{pmatrix}$. What are its determinant and the sum of its diagonal?
+++ Another hint
Show first that $x^2 - \varepsilon xy + y^2$ does not change. Write it as a sum of two squares.
+++ Ours
Let $X = x - \varepsilon y$ and $Y = y + \varepsilon X$. Then
$$X^2 - \varepsilon XY + Y^2 = X^2 + Y(Y - \varepsilon X) = X^2 + Yy = X^2 + y^2 + \varepsilon Xy ,$$
and $X(X + \varepsilon y) + y^2 = Xx + y^2 = x^2 - \varepsilon xy + y^2$. So this number stays the same.

It is $\bigl(x - \frac\varepsilon2y\bigr)^2 + \bigl(1 - \frac{\varepsilon^2}4\bigr)y^2$. For $\varepsilon < 2$ the second bracket is positive. So with the coordinates $u = x - \frac\varepsilon2y$ and $v = \sqrt{1 - \frac{\varepsilon^2}4}\,y$ it is $u^2 + v^2$, and the curves are ellipses. In these coordinates $QP$ keeps all lengths, and its determinant is $1$. So it is a turn, by some angle $\vartheta$. The sum of the diagonal does not depend on the coordinates, so $2\cos\vartheta = 2 - \varepsilon^2$, and this is $4\sin^2\frac\vartheta2 = \varepsilon^2$. By exchanging the sense of the coordinates, if necessary, $\vartheta$ lies between $0$ and $\pi$.

For $\varepsilon = 1$ one has $\sin\frac\vartheta2 = \frac12$ and $\vartheta = 60$ degrees. One is back after $6$ steps, exactly and with whole numbers only: $(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)$. For $\varepsilon = \sqrt2$ it is $\vartheta = 90$ degrees, and $4$ steps.
:::

So two pushes, neither of which turns anything, make together a turn. For small $\varepsilon$ the ellipse is nearly a circle. The same trick is used when one calculates the ways of planets over many millions of years: one changes first the speeds by the forces and then the places by the *new* speeds. Otherwise the planets would slowly fly outwards in the computer.

What is behind it? Let $B = \begin{pmatrix} 0 & -1\\ 0 & 0\end{pmatrix}$ and $C = \begin{pmatrix} 0 & 0\\ 1 & 0\end{pmatrix}$. As $B^2 = C^2 = 0$, we have $P = 1 + \varepsilon B = e^{\varepsilon B}$ and $Q = e^{\varepsilon C}$. And $B + C$ is the quarter turn $J$, for which $e^{tJ}$ is the turn by the angle $t$. So one follows $B$ for a tiny time, then $C$ for a tiny time, then $B$ again, and so on. In the end it is as if one had followed both at once.

:::law A little of each in turn
For any two square tables $A$ and $B$ with the same number of rows
$$\bigl(e^{\frac1nA}e^{\frac1nB}\bigr)^n \to e^{A+B} \quad\text{for } n \to \infty .$$
:::

:::try trotter
Prove it. Let $X = e^{\frac1nA}e^{\frac1nB}$ and $Y = e^{\frac1n(A+B)}$.
+++ A hint
How large is $X - Y$? And how does one get from $X - Y$ to $X^n - Y^n$?
+++ Another hint
$X^n - Y^n = X^{n-1}(X - Y) + X^{n-2}(X - Y)Y + \dots + (X - Y)Y^{n-1}$.
+++ Ours
We measure a table $M$ by a number $\|M\|$ with $\|M + N\| \le \|M\| + \|N\|$ and $\|MN\| \le \|M\|\,\|N\|$, for example by the number of rows times the largest absolute value of an entry. Let $c = \|A\| + \|B\|$.

From the series $X = 1 + \frac1n(A + B) + R$ and $Y = 1 + \frac1n(A + B) + R^\prime$, where the rests contain only products of at least two factors $\frac1nA$, $\frac1nB$. The sum of all such terms is at most $e^{c/n} - 1 - \frac cn \le \frac{c^2}{n^2}e^c$. So $\|X - Y\| \le \frac{2c^2e^c}{n^2}$.

In the formula of the second hint all products in the middle cancel. There are $n$ terms. The powers of $X$ and $Y$ in them have together $n - 1$ factors, and if one multiplies the series out, one sees that each term is at most $e^{c}\,\|X - Y\|$, up to the fixed factor $\|1\|^2$, which comes in if an exponent is $0$. So $\|X^n - Y^n\| \le \|1\|^2\,\frac{2c^2e^{2c}}n$, and this tends to $0$. And $Y^n = e^{A+B}$.
:::

With operators on spaces of infinite dimension [the same is true](A:ana.semigroups.products) under suitable conditions. That is how one computes, for example, how a particle of quantum physics moves: one lets it fly freely for a short time, then lets only the force act, and so on.

:::found
- Two pushes, one sideways and one upwards, make a turn in other coordinates, and for $\varepsilon = 1$ it closes after six steps
- To follow $A + B$ one can follow $A$ and $B$ in turn, in short times
:::

# Half a step of Pascal
@ What is half of a table of whole numbers?

Here are two tables. The second has the numbers of Pascal's triangle in its rows.
$$N = \begin{pmatrix} 0 & 0 & 0 & 0\\ 1 & 0 & 0 & 0\\ 0 & 2 & 0 & 0\\ 0 & 0 & 3 & 0\end{pmatrix}, \qquad \begin{pmatrix} 1 & 0 & 0 & 0\\ 1 & 1 & 0 & 0\\ 1 & 2 & 1 & 0\\ 1 & 3 & 3 & 1\end{pmatrix} .$$

:::piece pascal
:::

*Move the time.* What you see is $e^{tN}$, for the table $N$ with six rows. *At which times are all numbers whole? What does one have to do twice in order to get Pascal's triangle?*

:::try pascal
Show that $e^N$ is Pascal's triangle, for any number of rows. Which table gives Pascal's triangle if one multiplies it by itself?
+++ A hint
Let the column $(1, x, x^2, x^3)$ stand to the right of $N$. What is the product?
+++ Ours
Let $p(x)$ be the column $(1, x, x^2, \dots, x^m)$. Then $Np(x) = (0, 1, 2x, \dots, mx^{m-1})$. That is the derivative $p^\prime(x)$. So $p(x + t)$, as a function of $t$, follows the law $q^\prime = Nq$, and begins at $p(x)$. As there is only one such motion, $e^{tN}p(x) = p(x + t)$. In the row with the number $i$, counted from $0$, this says
$$(x + t)^i = \sum_j\binom ijt^{i-j}\,x^j .$$
This is the binomial theorem. Since it holds for all $x$, the entry of $e^{tN}$ in the row $i$ and the column $j$ is $\binom ijt^{i-j}$. For $t = 1$ it is Pascal's triangle.

Half of the way is $e^{\frac12N}$, with the entries $\binom ij2^{-(i-j)}$. If one does it twice, one gets $e^{\frac12N}e^{\frac12N} = e^N$.
:::

In this proof something more general is hidden. Let $D$ be the operator that takes the derivative, on the space of all polynomials of degree at most $m$. It is an operator on a space of finite dimension, and $D^{m+1} = 0$. So the series for $e^{hD}$ has only finitely many terms.

:::law The derivative moves the curve
For each polynomial $f$ and each number $h$
$$e^{hD}f(x) = f(x + h) .$$
:::

:::try shift
Prove it. Which well known formula is this?
+++ A hint
Which law does $f(x + h)$ follow, as $h$ grows?
+++ Ours
The derivative of $f(x + h)$ with respect to $h$ is $f^\prime(x + h)$, so $D$ applied to the moved polynomial. At $h = 0$ it is $f$. By the only motion of this law $f(x + h) = e^{hD}f(x)$. Written out it is
$$f(x + h) = f(x) + hf^\prime(x) + \frac{h^2}2f^{\prime\prime}(x) + \dots + \frac{h^m}{m!}f^{(m)}(x) ,$$
the formula of Taylor.
:::

So the slope is the law, and moving to the side is what comes out if one follows it. Also the question back makes sense. Somebody can only read off values: $f(0), f(1), f(2), f(3)$. So they know the operator $E = e^D$, which moves by $1$. Can they find the slope from it? Then one needs the operator of which $E$ is the exponential, a *logarithm*. With $\Delta = E - 1$, so $\Delta f(x) = f(x + 1) - f(x)$, one expects
$$D = \Delta - \frac{\Delta^2}2 + \frac{\Delta^3}3 - \dots$$

:::try slopefromvalues
On polynomials this sum is finite. Why? Calculate from it a formula for $f^\prime(0)$ from the values at $0, 1, 2, 3$ that is right for all polynomials of degree at most $3$.
+++ A hint
What does $\Delta$ do with the degree?
+++ Another hint
To see that the sum is right, use this: if one puts the series $e^y - 1$ into $u - \frac{u^2}2 + \frac{u^3}3 - \dots$ for $u$, one gets $y$, and this is an identity between the coefficients.
+++ Ours
$\Delta$ lowers the degree by at least $1$, since the highest terms of $f(x + 1)$ and $f(x)$ are equal. So $\Delta^{m+1}f = 0$ if $f$ has degree $m$.

For small numbers $y$ we have $\log(1 + (e^y - 1)) = y$. So if one multiplies the series out, all coefficients except that of $y$ cancel. This calculation with coefficients holds word for word for $D$ in the place of $y$, because $D^{m+1} = 0$ and only finitely many terms occur.

With $\Delta f(0) = f(1) - f(0)$, $\Delta^2f(0) = f(2) - 2f(1) + f(0)$ and $\Delta^3f(0) = f(3) - 3f(2) + 3f(1) - f(0)$ one gets
$$f^\prime(0) = -\tfrac{11}6f(0) + 3f(1) - \tfrac32f(2) + \tfrac13f(3) .$$
Test it with $f = x$: $3 - 3 + 1 = 1$.
:::

This is how computers find slopes from values. And it works as an exchange of two languages: sentences about the operator $D$ are translated, by the exponential and by the logarithm, into sentences about moving by one step.

## Steps by chance

Now somebody tosses a coin before each step, and goes by $h$ to the right or by $h$ to the left. They begin at $x$. What is the mean of $f$ at the place where they are after one step? It is the mean of $f(x + h)$ and $f(x - h)$, so
$$\frac{e^{hD} + e^{-hD}}2\,f(x) = \Bigl(1 + \frac{h^2D^2}2 + \frac{h^4D^4}{24} + \dots\Bigr)f(x) .$$
The first power of $D$ has gone, because to the left and to the right weigh the same. The law of this walk is not the slope but the *second* derivative.

:::law Coins and the second derivative
Let $f$ be a polynomial and $t \ge 0$. Somebody begins at $x$ and takes $n$ steps of the length $\sqrt{2t/n}$, each to the right or to the left with the chance $\frac12$, independently. The mean of $f$ at the place where they arrive tends to $e^{tD^2}f(x)$ for $n \to \infty$.
:::

:::try coins
Prove it. Then calculate $e^{tD^2}x^4$. What does it say about the mean of the fourth power of the distance from the beginning?
+++ A hint
What is the mean after $n$ steps, written as a power of an operator?
+++ Another hint
As with the logarithm of $E$ one can write $1 + \frac{y^2}2 + \frac{y^4}{24} + \dots = e^{\ell(y)}$ with a series $\ell(y) = \frac{y^2}2 - \frac{y^4}{12} + \dots$
+++ Ours
The mean after one step is $T = \frac12(e^{hD} + e^{-hD})$, applied to $f$. After the first step the same begins anew, so after $n$ steps the mean is $T^nf$.

On the polynomials of degree at most $m$ we have $T = e^{\ell(hD)}$, where $\ell(hD)$ has only finitely many terms, all with even powers of $hD$ from the second on. So $T^n = e^{n\ell(hD)}$. With $h^2 = \frac{2t}n$
$$n\,\ell(hD) = tD^2 - \frac{t^2}{3n}D^4 + \dots ,$$
and all terms after the first tend to $0$. The entries of $e^A$ depend continuously on those of $A$, so $T^n$ tends to $e^{tD^2}$.

$e^{tD^2}x^4 = x^4 + 12tx^2 + \frac{t^2}2 \cdot 24 = x^4 + 12tx^2 + 12t^2$. At $x = 0$ it is $12t^2$. For $n$ steps of the length $1$ one has $t = \frac n2$, and so the mean of the fourth power of the distance is about $3n^2$, when that of the square is $n$.
:::

So also chance can follow a law, if one asks only for means. The operator $D^2$ is that of heat, and we shall meet it again on a space where the series no longer helps.

:::answer 1
**What does it mean to take the exponential of an operator?** What has become clearer? What is the exponential of the derivative, and what would be a logarithm?
:::

:::found
- Pascal's triangle is an exponential, and one can go half of the way to it
- The exponential of the derivative is the step to the side
- From the values of a polynomial at whole places one gets the slope by a logarithm
- Many small steps by chance follow the law of the second derivative
:::

# Into a narrow space
@ What can two motions do together that none of them can?

An armchair on wheels can do two things: it can roll in the direction in which it looks, and it can turn on the spot. It cannot move sideways. Now it stands beside a wall with its side to it, and it should stand one metre further to the left, looking in the same direction. In a large hall this is simple: turn by a right angle, roll, turn back. But the room is narrow, so that it can only turn by a few degrees.

:::piece chair
:::

*Bring the chair onto the golden outline.* You may turn it only a little in each direction. *Which order of moves brings it sideways, without bringing it forwards?*

:::try fourmoves
Turn to the left by $\alpha$, roll forwards by $a$, turn back, and roll backwards by $a$. Where is the chair now? And how can one do it so that it has moved exactly to the left and not at all along the wall?
+++ Ours
Let it look along the first axis at the beginning. Rolling forwards it moves by $(a\cos\alpha, a\sin\alpha)$, rolling backwards by $(-a, 0)$. Altogether it is at $\bigl(-a(1 - \cos\alpha), a\sin\alpha\bigr)$. So it has moved to the left, and a little back.

Now do the reflected thing: turn to the right by $\alpha$, roll backwards by $a$, turn back, and roll forwards by $a$. This gives $(-a\cos\alpha, a\sin\alpha) + (a, 0)$. The sum of both is $(0, 2a\sin\alpha)$, exactly to the left.
:::

If one had been allowed to exchange the moves, if "turn and then roll" were the same as "roll and then turn", nothing would have come out at all: each move is taken back once. So the sideways motion comes only from the fact that the two *do not commute*. We write this down for any two operators.

:::law What is left of going round
For two square tables $A$ and $B$ with the same number of rows
$$e^{sA}e^{sB}e^{-sA}e^{-sB} = 1 + s^2(AB - BA) + s^3R(s) ,$$
where the entries of $R(s)$ stay bounded for $|s| \le 1$.
:::

:::try goinground
Prove it. Why is there no term with $s$ alone?
+++ A hint
Multiply out the four series up to $s^2$.
+++ Ours
The terms with $s$ are $A + B - A - B = 0$. The terms with $s^2$ are the four squares, which together are $A^2 + B^2$, and the products of two different factors in their order: $AB - A^2 - AB - BA - B^2 + AB$. Together this is $AB - BA$. All other terms contain at least three factors $s$. Their sum is $s^3$ times a series whose entries, for $|s| \le 1$, are bounded by those of the product of four exponential series.
:::

One calls $AB - BA$ the *commutator* of $A$ and $B$. For the chair we describe rolling and turning by tables with three rows, which act on columns $(x, y, 1)$:
$$F = \begin{pmatrix} 0 & 0 & 1\\ 0 & 0 & 0\\ 0 & 0 & 0\end{pmatrix}, \qquad J = \begin{pmatrix} 0 & -1 & 0\\ 1 & 0 & 0\\ 0 & 0 & 0\end{pmatrix} .$$

:::try sideways
What are $e^{aF}$ and $e^{\alpha J}$? Calculate $JF - FJ$ and its exponential. What does the chair do under it?
+++ Ours
$F^2 = 0$, so $e^{aF} = 1 + aF$, which adds $a$ to the first coordinate. $e^{\alpha J}$ turns about the point $0$ by $\alpha$. We have
$$JF = \begin{pmatrix} 0 & 0 & 0\\ 0 & 0 & 1\\ 0 & 0 & 0\end{pmatrix}, \qquad FJ = 0 .$$
Let $G = JF - FJ = JF$. Then $G^2 = 0$, and $e^{aG} = 1 + aG$ adds $a$ to the second coordinate. That is the motion to the left, which the chair cannot do. In small steps of the size $s$ it can do it nevertheless: four moves bring it to the left by about $s^2$.
:::

So for a chair that may only roll and turn no place is out of reach. For a car it is a little harder, as it cannot turn on the spot. It can turn the front wheels and roll. But with a commutator of a commutator it also gets sideways into its parking space. That is why it takes so long.

If $A$ and $B$ commute, everything is easy. Then it does not matter in which order the small steps are done, and [$e^{A+B} = e^Ae^B$](A:ana.ode.exponential). In general [this is false](A:ana.ode.false-sum). Between the two extremes there is a beautiful case: $A$ and $B$ do not commute, but their commutator $C = AB - BA$ commutes with both.

:::law The order costs an area
Let $C = AB - BA$ commute with $A$ and with $B$. Then
$$e^Ae^B = e^{A + B + \frac12C} .$$
For numbers $x_1, y_1, \dots, x_k, y_k$ with $x_1 + \dots + x_k = 0$ and $y_1 + \dots + y_k = 0$ one has
$$e^{x_1A + y_1B}\,e^{x_2A + y_2B}\cdots e^{x_kA + y_kB} = e^{qC} ,$$
where $q$ is the area round which one goes if one takes in the plane the steps $(x_1, y_1), \dots, (x_k, y_k)$ one after the other, counted positive against the clock.
:::

:::try areacost
Prove it. For the first part show that $F(t) = e^{tA}e^{tB}e^{-\frac{t^2}2C}$ satisfies $F^\prime = (A + B)F$.
+++ A hint
First show $e^{tA}B = (B + tC)e^{tA}$. Which law do both sides follow?
+++ Another hint
For the second part: what is $e^{xA + yB}e^{x^\prime A + y^\prime B}$? The area of the triangle with the corners $0$, $(x, y)$ and $(x + x^\prime, y + y^\prime)$ is $\frac12(xy^\prime - yx^\prime)$, with a sign.
+++ Ours
Let $G(t) = e^{tA}Be^{-tA}$. Then $G^\prime(t) = e^{tA}(AB - BA)e^{-tA} = C$, because $C$ commutes with $A$. So $G(t) = B + tC$.

Hence $F^\prime(t) = AF + e^{tA}Be^{tB}e^{-\frac{t^2}2C} - tCF = AF + (B + tC)F - tCF = (A + B)F$, and $F(0) = 1$. So $F(t) = e^{t(A+B)}$. For $t = 1$ this is $e^Ae^B = e^{A+B}e^{\frac12C} = e^{A+B+\frac12C}$.

The commutator of $xA + yB$ and $x^\prime A + y^\prime B$ is $(xy^\prime - yx^\prime)C$, and it commutes with both. So
$$e^{xA+yB}e^{x^\prime A+y^\prime B} = e^{(x+x^\prime)A + (y+y^\prime)B + \frac12(xy^\prime - yx^\prime)C} .$$
If one goes on, the first two coefficients add up the steps, and with each step the area of the triangle between $0$, the place before and the place after is added to the coefficient of $C$. At the end one is back at $0$, and the sum of these triangles with their signs is the area inside. (If the way crosses itself, this sum is what we mean by the area.)
:::

:::try staircase
Let $A = \begin{pmatrix} 0 & 1 & 0\\ 0 & 0 & 0\\ 0 & 0 & 0\end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 & 0\\ 0 & 0 & 1\\ 0 & 0 & 0\end{pmatrix}$. Somebody goes round a field, in straight pieces, and multiplies for each piece $(x, y)$ the table $e^{xA + yB}$ to the right of what they have. What stands at the end in the corner at the top on the right?
+++ Ours
$C = AB - BA = AB$ has the single entry $1$ in this corner. It commutes with $A$ and $B$, as all products with it are $0$. So at the end the table is $1 + qC$, and in the corner stands the area of the field. In each step one needs to know only the piece that one has just walked.
:::

That one can measure an area by only walking round it is known from other reasons too. Here one sees it as a price: whoever brings two motions into another order pays for it with an area.

:::found
- Rolling and turning on the spot make together a motion to the side, and it is the commutator
- If the commutator commutes with both operators, going round closed ways gives the exponential of the area times the commutator
:::

# On the saddle
@ Can two bad laws together be a good one?

A ball lies exactly in the middle of a saddle. To the front and to the back it goes up, to the left and to the right it goes down. So the ball runs off to the side. If the saddle is turned by a right angle, it runs off in the other direction. Now somebody turns the saddle by a right angle again and again, quickly.

:::piece saddle
:::

The picture shows the way of the ball seen from above. *Change the time between two turns of the saddle.* *Is there a time for which the ball stays?*

We suppose that the surface is so flat that the force is proportional to the distance from the middle, and choose the units so that
$$x^{\prime\prime} = x, \quad y^{\prime\prime} = -y \qquad\text{and then}\qquad x^{\prime\prime} = -x, \quad y^{\prime\prime} = y ,$$
in turn, each for the time $a$. So it is enough to look at $x$ alone, which is first pushed away and then pulled back. Two numbers describe the state, the place $x$ and the speed $v = x^\prime$. The two laws for $(x, v)$ have the tables
$$A = \begin{pmatrix} 0 & 1\\ 1 & 0\end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 1\\ -1 & 0\end{pmatrix} .$$

:::try round
Calculate $e^{aA}$ and $e^{aB}$ from the series, and with them the table $M = e^{aB}e^{aA}$ for one round. Show that $\det M = 1$ and that the sum of its diagonal is $2\cos a\cosh a$.
+++ A hint
$A^2 = 1$ and $B^2 = -1$. Here $\cosh a = \frac{e^a + e^{-a}}2$ and $\sinh a = \frac{e^a - e^{-a}}2$.
+++ Ours
From $A^2 = 1$ the even powers give $\cosh a$ and the odd ones $\sinh a$:
$$e^{aA} = \begin{pmatrix} \cosh a & \sinh a\\ \sinh a & \cosh a\end{pmatrix}, \qquad e^{aB} = \begin{pmatrix} \cos a & \sin a\\ -\sin a & \cos a\end{pmatrix} .$$
Both determinants are $1$, because the diagonals of $A$ and $B$ have the sum $0$. In the product the diagonal is $\cos a\cosh a + \sin a\sinh a$ and $-\sin a\sinh a + \cos a\cosh a$. The sum is $2\cos a\cosh a$.
:::

:::law Held or lost
Let $M$ be a real table with two rows and the determinant $1$, and let $\tau$ be the sum of its diagonal. If $|\tau| < 2$, then for each vector $z$ all $M^kz$ stay within a fixed distance. If $|\tau| > 2$, there are vectors for which $M^kz$ grows without bound.
:::

:::try heldorlost
Prove it. Then show that the ball stays for each $a$ with $0 < a < \frac\pi2$, and that it is lost for $a = 3$.
+++ A hint
The factors of $M$ are the zeros of $t^2 - \tau t + 1$.
+++ Another hint
For the second part look at the slope of $\cos a\cosh a$.
+++ Ours
If $|\tau| < 2$, the polynomial $t^2 - \tau t + 1$ has two different complex zeros that are conjugate to each other. Their product is $1$, so both have the absolute value $1$. Over the complex numbers $M$ has a basis of two vectors on kept lines, and $z = z_1 + z_2$ goes to $\lambda^kz_1 + \bar\lambda^kz_2$, whose length is at most $|z_1| + |z_2|$. If $|\tau| > 2$, there are two real zeros with the product $1$, and one of them has an absolute value larger than $1$. A vector on its line grows without bound.

Let $f(a) = \cos a\cosh a$. Then $f(0) = 1$, $f\bigl(\frac\pi2\bigr) = 0$, and $f^\prime(a) = \cos a\cosh a\,(\tanh a - \tan a)$. For $0 < a < \frac\pi2$ we have $\tanh a < a < \tan a$, so $f$ falls from $1$ to $0$. Hence $0 < f < 1$ and $|\tau| < 2$. Between two rounds the ball does not get far either, since the two laws act only for the time $a$ each. The same holds for $y$, where the order of the two laws is exchanged, and the sum of the diagonal is the same.

For $a = 3$ we have $\cos 3 \approx -0.99$ and $\cosh 3 \approx 10.07$. So $|\tau| \approx 19.9$.
:::

It goes well even a little longer, as long as $\cos a\cosh a > -1$, which is up to $a \approx 1.875$. After that the ball is lost for most times, except in narrow intervals round those at which $\cos a = 0$.

:::try average
If $a$ is very small, the law on taking a little of each in turn says what one gets: nearly the motion with the law $\frac12(A + B)$, for the time $2a$ in each round. Which motion is this, and why does it not tell whether the ball stays?
+++ Ours
$\frac12(A + B) = \begin{pmatrix} 0 & 1\\ 0 & 0\end{pmatrix}$, so $x^\prime = v$ and $v^\prime = 0$. That is a ball on a flat table. It neither is held nor pushed away, but every small speed carries it off slowly. So one is just on the border, where $\tau = 2$. What holds the ball is the next term, which the limit does not show: $\cos a\cosh a = 1 - \frac{a^4}6 + \dots$ is a little *less* than $1$.
:::

This is more than a game with balls. An electric field that rests cannot hold a charged particle in empty space: wherever it pulls from two sides, it pushes in a third direction. Wolfgang Paul let the field change its sign quickly, and in this way he could hold single ions. For this he [received a share of the Nobel Prize](https://en.wikipedia.org/wiki/Quadrupole_ion_trap) for physics in 1989. Large accelerators keep their beams together by the same trick, with magnets that pull together in one direction and apart in the other, in turn.

And it goes the other way round too.

:::try goodgood
Two good laws can make a bad one. Let $A = \begin{pmatrix} 0 & 2\\ -\frac12 & 0\end{pmatrix}$ and $B = \begin{pmatrix} 0 & \frac12\\ -2 & 0\end{pmatrix}$. Show that under each of the two laws alone every motion is closed. Then find times at which one has to switch so that the motion grows without bound.
+++ A hint
$A^2 = B^2 = -1$.
+++ Ours
As $A^2 = -1$, we have $e^{tA} = \cos t + A\sin t$, and this has the period $2\pi$. The same holds for $B$. The points run on ellipses, in the first case on flat ones, in the second case on upright ones.

After a quarter of a period $e^{\frac\pi2A} = A$ and $e^{\frac\pi2B} = B$. And
$$AB = \begin{pmatrix} -4 & 0\\ 0 & -\frac14\end{pmatrix} .$$
So if one follows $B$ and $A$ in turn, each for the time $\frac\pi2$, the first coordinate is multiplied by $-4$ in each round. In this way a child on a swing gets higher and higher, by standing up and sitting down at the right moments. Each position alone would only let it swing to and fro.
:::

So it is not enough to look at each law alone and ask whether it is a good one. Between the laws and the long run stands the product of their exponentials, and there the order matters, and the times.

:::read R:dev.ana.ode.stability.worse-before-better | What do the powers of a matrix do in the long run?
There one law is given, and everything dies out, but first it grows.
:::

:::found
- Two laws, each of which loses the ball, hold it if they change quickly enough
- Two laws, each of which goes round in closed curves, can drive a motion to infinity
:::

# Between two counts
@ Can one see afterwards whether the law was always the same?

In a town there are people who read the morning paper and people who do not. At the beginning of the year all are asked, and at the end of the year again. Of the readers the part $a$ has stopped. Of the others the part $b$ has begun. That is all that is known:
$$M = \begin{pmatrix} 1 - a & a\\ b & 1 - b\end{pmatrix} .$$
Did this happen evenly in the course of the year, with a constant readiness to change? Or must something have happened in between?

An even change is this. At each moment a reader stops with the rate $\alpha \ge 0$, and a non reader begins with the rate $\beta \ge 0$. In a tiny time $\varepsilon$ the part $\varepsilon\alpha$ of the readers stops. So a tiny step is $1 + \varepsilon G$ with $G = \begin{pmatrix} -\alpha & \alpha\\ \beta & -\beta\end{pmatrix}$, and after one year one has $e^G$. Somebody may change several times within the year.

:::piece counts
:::

Each point of the square is a possible result $(a, b)$. *Pull it.* The curve shows how one gets there from $(0, 0)$ by an even change. *For which points does one find such a way, and for which not?*

:::law Two counts
Let $0 \le a \le 1$ and $0 \le b \le 1$. There are rates $\alpha, \beta \ge 0$ with $e^G = M$ if and only if $a + b < 1$.
:::

:::try twocounts
Prove it, and find the rates.
+++ A hint
$G^2 = -(\alpha + \beta)G$.
+++ Ours
Let $s = \alpha + \beta$. From $G^2 = -sG$ comes $G^k = (-s)^{k-1}G$. For $s > 0$ the series is
$$e^G = 1 + \frac{1 - e^{-s}}sG .$$
So $a = \frac{1 - e^{-s}}s\alpha$ and $b = \frac{1 - e^{-s}}s\beta$, and $a + b = 1 - e^{-s} < 1$. For $s = 0$ everything stays, and $a = b = 0$.

Conversely let $0 < a + b < 1$. Take $s = -\log(1 - a - b) > 0$, $\alpha = \frac{as}{a+b}$ and $\beta = \frac{bs}{a+b}$. Then $\alpha + \beta = s$, and the formula gives just $a$ and $b$.

In the course of the year the point runs on the straight line from $0$ in the direction $(a, b)$, more and more slowly, towards the line $a + b = 1$, which it never reaches.
:::

So if more than half of both groups have changed sides, no even change can be the explanation. It does not even help to let the rates vary during the year.

:::try varying
Show that also if the year is divided into pieces with different rates, one has $a + b < 1$ at the end.
+++ A hint
Calculate $\det M$.
+++ Ours
$\det M = (1 - a)(1 - b) - ab = 1 - a - b$. For each piece this is $\det e^{rG} = e^{-rs} > 0$, where $r$ is its length. The table for the whole year is the product of those for the pieces, and its determinant is the product of positive numbers.
:::

The determinant is a witness that cannot be bribed. But with three groups it is not enough. Let the groups be $1, 2, 3$, and let $m_{ij}$ be the part of the group $i$ that is in the group $j$ after one year. The rates $g_{ij} \ge 0$ for $i \ne j$ are again the parts that go over in a tiny time, divided by this time, and $g_{ii}$ is such that each row has the sum $0$.

:::try zeros
Show that no even change leads to
$$M = \begin{pmatrix} \frac12 & \frac12 & 0\\ 0 & \frac12 & \frac12\\ \frac12 & 0 & \frac12\end{pmatrix} ,$$
although $\det M = \frac14$ is positive.
+++ A hint
Some go from $1$ to $2$, and some from $2$ to $3$. But nobody from $1$ to $3$?
+++ Another hint
Choose $c$ so large that $G + c$ has no negative entry. Then $e^G = e^{-c}e^{G+c}$.
+++ Ours
Let $e^G = M$ and $H = G + c$, without negative entries. Then $e^G = e^{-c}\sum\frac{H^k}{k!}$, and an entry of it is positive exactly if the same entry of some power $H^k$ is positive. As $m_{12} > 0$ and $m_{23} > 0$, there are $k$ and $l$ for which $H^k$ has a positive entry at $(1, 2)$ and $H^l$ one at $(2, 3)$. Then $H^{k+l}$ has a positive entry at $(1, 3)$, since $H^{k+l} = H^kH^l$ and nothing negative occurs. So $m_{13} > 0$. But $m_{13} = 0$.
:::

*If a way is open at all in an even change, it is open after any time, however short.* This is a law of such motions, and it follows from the series.

Between two counts one cannot look. Biologists have the same question when they compare the letters of the same gene in two kinds of animals, and banks when they compare the ratings of firms at the beginning and the end of a year.

For tables in general the question is which ones are exponentials at all. [Each complex table with an inverse is one](A:ana.ode.logarithm). Over the real numbers it is not so, as a mirror has a negative determinant.

:::read R:dev.ana.ode.logarithm.wheels-that-turn-back | Can every movement be stopped half way?
There are the logarithms, and why a law is not the only one.
:::

:::answer 2
**What does it mean to take the exponential of an operator?** What is lost if one sees only the result and not the law?
:::

:::found
- For two groups a change during a year can be even exactly if $a + b < 1$
- In an even change each way that is ever open is open after any time
:::

# Without tables
@ What remains if the series fails?

So far all spaces had finite dimension. But the derivative acts on all functions that have one, and moving to the side on all functions whatever. Is moving still the exponential of the derivative?

Let $f(x) = e^{-1/x^2}$ for $x \ne 0$ and $f(0) = 0$. All derivatives of this function exist, and [at the point $0$ all are $0$](https://en.wikipedia.org/wiki/Non-analytic_smooth_function). So the series $f(0) + hf^\prime(0) + \frac{h^2}2f^{\prime\prime}(0) + \dots$ is $0$, but $f(h)$ is not. The motion to the side goes on without any trouble. The law is still that of the derivative. Only the series no longer knows about it.

So one should not hang on to the series. What is it that one really wants to keep? For $S(t) = e^{tA}$ we had two things: $S(0) = 1$, and whoever moves for the time $s$ and then for the time $t$ has moved for the time $s + t$.

:::law Every even motion has a law
Let $S(t)$ for $t \ge 0$ be square tables with the same number of rows whose entries depend continuously on $t$, with $S(0) = 1$ and $S(s + t) = S(s)S(t)$ for all $s, t \ge 0$. Then there is exactly one table $A$ with $S(t) = e^{tA}$ for all $t \ge 0$.
:::

:::try evenmotion
Prove it. The difficulty is that nobody has said that $S$ has a derivative.
+++ A hint
An integral of a continuous function has a derivative. Let $L = \int_0^\varepsilon S(r)\,dr$, entry by entry. What is $S(t)L$?
+++ Another hint
For small $\varepsilon$ the table $L$ has an inverse. Why?
+++ Ours
$\frac1\varepsilon L$ tends to $S(0) = 1$ for $\varepsilon \to 0$, because $S$ is continuous. So its determinant tends to $1$, and for some small $\varepsilon > 0$ the table $L$ has an inverse. Now
$$S(t)L = \int_0^\varepsilon S(t + r)\,dr = \int_t^{t+\varepsilon}S(r)\,dr .$$
The right side has a derivative with respect to $t$. So $S(t) = \bigl(\int_t^{t+\varepsilon}S(r)\,dr\bigr)L^{-1}$ has one too.

Let $A = S^\prime(0)$. From $S(t + s) = S(s)S(t)$ comes $S^\prime(t) = AS(t)$, if one takes the derivative with respect to $s$ at $s = 0$. There is only one motion with this law and the beginning $1$, so $S(t) = e^{tA}$. And $A$ is determined, as the derivative at $0$.
:::

So in finite dimension *following a law* and *moving evenly* are the same. In infinite dimension one takes the even motion itself as the exponential, and the law is what one sees at its beginning. That this is more than another word one sees from heat.

Let $u(x)$ be the temperature along a thin rod that is as long as one likes. It changes by the law $u^\prime = u_{xx}$, where on the left is the change in time and on the right the second derivative in space: where the curve is hollow it becomes warmer. So the motion ought to be $e^{tA}$, where $A$ takes the second derivative.

:::try waves
What does $A$ do with a wave $\sin kx$? So what should become of it after the time $t$? What should have been at the time $-t$?
+++ Ours
The second derivative is $-k^2\sin kx$. So the wave keeps its line, with the factor $-k^2$, and after the time $t$ it is $e^{-k^2t}\sin kx$. The finer the wave, the faster it vanishes.

At the time $-t$ it would have been $e^{k^2t}\sin kx$. For $k = 10$ and $t = 1$ this is a factor with $44$ digits. So a wrinkle that no thermometer would notice could have been as great as one likes a moment ago.
:::

So heat [goes only forwards](A:ana.semigroups.heat). $A$ is no longer bounded, as its factors $-k^2$ are as large as one likes. This also takes its revenge on the tiny steps.

:::piece rod
:::

Here a rod is divided into $40$ small pieces. In each step the temperature $u_j$ of a piece is changed by $r(u_{j-1} - 2u_j + u_{j+1})$. That is the step $1 + rA$, where $A$ now is a table. *Take steps with small $r$ and then with larger $r$.* *From which $r$ on does it go wrong, and how does it look? What does the other kind of step do?*

:::try stepsize
Think of the pieces as closed to a ring. Look at the distribution in which the temperatures are in turn $1$ and $-1$. By what is it multiplied in one step? For which $r > 0$ does it die out?
+++ Ours
At a piece with $1$ the change is $r(-1 - 2 - 1) = -4r$. So the whole distribution is multiplied by $1 - 4r$. It dies out exactly if $|1 - 4r| < 1$, so if $r < \frac12$. For $r > \frac12$ it grows with a changing sign, and the smallest error of this kind makes a wild zigzag in the end.
:::

There is a way out. Instead of $1 + \varepsilon A$ one takes the step $(1 - \varepsilon A)^{-1}$: one looks for the distribution from which one would come back to the present one by a step *backwards*. For numbers it makes no difference in the limit, as $\bigl(1 - \frac wn\bigr)^{-n}$ also tends to $e^w$.

:::try implicit
By what is a wave with the factor $-\kappa$, $\kappa \ge 0$, multiplied in $n$ steps of the time $\frac tn$, in the first way and in the second way? Compare for large $\kappa$.
+++ Ours
In the first way by $\bigl(1 - \frac{\kappa t}n\bigr)^n$, in the second by $\bigl(1 + \frac{\kappa t}n\bigr)^{-n}$. For a fixed $\kappa$ both tend to $e^{-\kappa t}$. But for a fixed $n$ and large $\kappa$ the first becomes as large as one likes, while the second always lies between $0$ and $1$. So no wave, however fine, can grow in the second way.
:::

This is the better form of the tiny steps. In this form they [still work](A:ana.semigroups.products) for very many unbounded laws. So the exponential survives the loss of its series, and even the loss of the steps $1 + \frac1nA$. What remains is the even motion and the law that it follows.

:::found
- In finite dimension every continuous even motion is $e^{tA}$ for exactly one $A$
- For heat the time runs only forwards, and small steps of the simple kind can go wrong
- Steps of the form $(1 - \varepsilon A)^{-1}$ never let a dying wave grow
:::

# Your turn
@ What else can one follow?

## Four problems

:::try parallelogram
**Any four dogs.** Four dogs start from any four places $z_1, z_2, z_3, z_4$ of the plane, and each runs towards the next one with a speed equal to the distance. Let $m$ be the mean of the four places. Show that $m$ stays where it is. Then show: if at the beginning not both $z_1 - z_3$ and $z_2 - z_4$ are $0$, then the four come nearer and nearer to forming a parallelogram, measured by their size.
+++ A hint
Look at $d = z_1 - z_2 + z_3 - z_4$. When is it $0$?
+++ Another hint
Which law do $p = z_1 - z_3$ and $q = z_2 - z_4$ follow?
+++ Ours
The law is $z_j^\prime = z_{j+1} - z_j$, where $z_5 = z_1$. The sum of the right sides is $0$, so the mean stays.

$d^\prime = (z_2 - z_1) - (z_3 - z_2) + (z_4 - z_3) - (z_1 - z_4) = -2d$. So $d$ dies out like $e^{-2t}$. And $d = 0$ means $z_1 + z_3 = z_2 + z_4$: the two diagonals have the same middle, and this is a parallelogram (perhaps a flat one).

For the diagonals $p^\prime = (z_2 - z_1) - (z_4 - z_3) = q - p$ and $q^\prime = (z_3 - z_2) - (z_1 - z_4) = -p - q$. So $|p|^2 + |q|^2$ has the derivative $2(p \cdot q - |p|^2) + 2(-p \cdot q - |q|^2) = -2(|p|^2 + |q|^2)$. Hence $\sqrt{|p|^2 + |q|^2}$ dies out exactly like $e^{-t}$. Compared with this size, $d$ dies out like $e^{-t}$ too. So the deviation from a parallelogram vanishes also in proportion to the size.
:::

:::try projection
**Everybody listens to the mean.** (a) Let $P^2 = P$. Calculate $e^{tP}$. (b) In a group of $n$ people everybody has an opinion, a number $u_j$, and changes it by the law $u_j^\prime = m - u_j$, where $m$ is the mean of all opinions. Write down $u_j(t)$.
+++ Ours
(a) All powers $P^k$ with $k \ge 1$ are $P$. So $e^{tP} = 1 + \bigl(t + \frac{t^2}2 + \dots\bigr)P = 1 + (e^t - 1)P$.

(b) Let $P$ be the operator that replaces each opinion by the mean. Then $P^2 = P$, and the law is $P - 1$. So $e^{t(P-1)} = e^{-t}\bigl(1 + (e^t - 1)P\bigr) = e^{-t} + (1 - e^{-t})P$, and $u_j(t) = m + e^{-t}(u_j(0) - m)$, where $m$ is the mean at the beginning. It does not change.
:::

:::try sumofneighbours
**Two neighbours.** Find a polynomial $F$ with $F(x) + F(x + 1) = 2x^3$ for all $x$. Is it the only one?
+++ A hint
$(1 + e^D)F = 2x^3$. So divide by $1 + e^D$.
+++ Another hint
$\frac2{1 + e^y} = 1 - \frac y2 + \frac{y^3}{24} - \dots$
+++ Ours
If one multiplies $1 - \frac y2 + 0 \cdot y^2 + \frac{y^3}{24}$ by $1 + e^y = 2 + y + \frac{y^2}2 + \frac{y^3}6 + \dots$, the terms up to $y^3$ are $2$, $y - y = 0$, $\frac12 - \frac12 = 0$ and $\frac16 - \frac14 + \frac1{12} = 0$. So on polynomials of degree at most $3$, where $D^4 = 0$, multiplying by $1 + e^D$ undoes the operator $\frac12\bigl(1 - \frac D2 + \frac{D^3}{24}\bigr)$. Hence
$$F(x) = x^3 - \tfrac32x^2 + \tfrac14 .$$
Test: $F(0) + F(1) = \frac14 - \frac14 = 0$.

It is the only one. The difference $H$ of two such polynomials satisfies $H(x + 1) = -H(x)$. If $H$ were not $0$, the highest terms on both sides would be equal and opposite at the same time.
:::

:::try backtozero
**When nothing has happened.** (a) Let $A$ be a table with $A^m = 0$ for some $m$, and $e^A = 1$. Show that $A = 0$. (b) Find a real table $A \ne 0$ with $e^A = 1$. (c) Show that a real table $A$ with $A^{\mathsf T} = A$ and $e^A = 1$ is $0$.
+++ A hint
(a) Take $A$ out of $e^A - 1$.
+++ Ours
(a) $0 = e^A - 1 = A\bigl(1 + \frac A2 + \frac{A^2}6 + \dots\bigr)$. The bracket is $1 + K$ with $K = A \cdot (\dots)$, where all factors commute, so $K^m = 0$. Then $1 + K$ has the inverse $1 - K + K^2 - \dots \pm K^{m-1}$. Multiply by it: $A = 0$.

(b) $A = \begin{pmatrix} 0 & -2\pi\\ 2\pi & 0\end{pmatrix}$, a full turn.

(c) [There is a basis](A:lin.spectral.real-spectral) in which $A$ is diagonal with real numbers $\lambda_j$. Then $e^A$ has the numbers $e^{\lambda_j}$, and $e^{\lambda_j} = 1$ only for $\lambda_j = 0$.
:::

## Still open

**Which yearly tables come from an even change?** For two groups the answer is $a + b < 1$. John Kingman made the question popular among mathematicians in 1962, and the condition for two groups, which he attributed to David Kendall, stands in his paper. For three groups there are complete criteria, with several cases. For four groups Michael Baake and Jeremy Sumner [have worked out](https://arxiv.org/abs/2311.02596) a part. For more groups nobody knows a handy criterion. Perhaps there is none: for the same question in quantum physics Toby Cubitt, Jens Eisert and Michael Wolf [have shown](https://arxiv.org/abs/0908.2128) that, as the number of states grows, it is at least as hard as the hardest problems whose solutions one can check quickly.

:::answer 3
**What does it mean to take the exponential of an operator?** Say it once more, now also for two laws that take turns, and for a law that has no table.
:::

:::ours
**Our answer.** An operator can be read as a law: at each place it says in which direction and how fast one has to go. Its exponential is where one arrives after one unit of time. One can get it from very many small steps $1 + \frac1nA$, from the series, or as the only motion with $x^\prime = Ax$.

If one follows two laws in turn in short times, one follows their sum. But if they do not commute, the order leaves a trace, and the first trace is the commutator. It moves the chair sideways, and it measures areas. So two laws in turn can do what neither can do alone. They can hold what each would lose, and lose what each would hold.

Not every table is the exponential of a law of the kind one wants. The result remembers whether the change can have been even, by its determinant and by its zeros.

In infinite dimension the series and the simple steps can fail. What remains is the even motion, in which the times add up. In finite dimension this alone already forces the exponential.
:::

:::found
- The dogs' way, and a circle from two pushes
- Pascal's triangle, the derivative as a law and the step to the side as its exponential
- Commutators as motions to the side and as areas
- How changing laws can hold a ball
- Which changes between two counts can have been even
- Every continuous even motion in finite dimension has a law
:::
