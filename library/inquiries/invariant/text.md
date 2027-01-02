title: Moving, but not away
question: Which lines and subspaces does an operator keep?
design: invariant
needs: matrices, linear maps, bases and dimension, determinant, polynomials, complex numbers, integrals, chance and mean
colour: #2b3f87
form: chapters

# Folding the sheet
@ Which shape keeps its shape?

Take a sheet of paper, lay it on its long side, and fold it in the middle, so that the long side is halved. Turn it, and you have a smaller sheet lying on its long side again. Is it a smaller copy of the first?

:::piece fold
:::

*Choose a sheet and fold it again and again.* A square sheet becomes a sheet with the sides $2 : 1$, then a square again. *Which sheet does not change its shape at all?*

:::try sheet
Let the long side be $x$ and the short side $y$. What are they after one fold? The sheet is at most twice as long as it is wide, so that $y$ becomes the long side. For which ratio $x : y$ is the shape the same? And what happens to all other sheets?
+++ A hint
The old short side is the new long side.
+++ Ours
The new sides are $y$ and $\frac x2$. The shape is the same if $x : y = y : \frac x2$, so if $x^2 = 2y^2$, and the ratio is $\sqrt2$. For any other sheet the ratio $r$ becomes $\frac2r$, and after the next fold it is $r$ again. So every sheet takes turns between two shapes, and only for $\sqrt2$ they are one.
:::

On 25 October 1786 Georg Christoph Lichtenberg described this sheet in [a letter](https://en.wikipedia.org/wiki/ISO_216). Today nearly the whole world writes on it. The largest sheet of the series A has the area of one square metre, and the others arise by halving.

:::try writing
So how long and how wide is the sheet after four folds, in millimetres?
+++ Ours
For the large sheet $x = \sqrt2\,y$ and $xy = 1$, so $y = 2^{-1/4}$ and $x = 2^{1/4}$ metres. After four folds both sides are a quarter of this. That is $\frac14 \cdot 1.18921$ and $\frac14 \cdot 0.84090$ metres, so $297.3$ and $210.2$ millimetres. The sheets that one can buy are $297$ by $210$.
:::

We describe the sheet by the point $(x, y)$ in the plane. Folding is the map $T(x, y) = (y, \frac x2)$. It is linear. Two sheets have the same shape if their points lie on the same line through $0$. So to ask for a sheet that keeps its shape is to ask for a *line* that $T$ maps into itself. The points of the line need not stay where they are. They may move on the line.

Linear maps from a space to itself are called *operators*. Let $T$ be an operator on a space $V$. We say that $T$ *keeps* a subspace $U$ if $Tu$ lies in $U$ for each $u$ in $U$. If $U$ is a line and $v \ne 0$ a vector on it, this means $Tv = \lambda v$ for some number $\lambda$, the *factor* of the line. The usual names are [eigenvector and eigenvalue](A:lin.invariant.roots).

:::try twolines
Folding keeps two lines of the plane. Find the second one, and the factors of both. How can one see from these that two folds do not change any shape?
+++ Ours
From $(y, \frac x2) = \lambda(x, y)$ comes $y = \lambda x$ and $\frac x2 = \lambda^2x$, so $\lambda = \pm\frac1{\sqrt2}$. The lines are $y = \frac{x}{\sqrt2}$ and $y = -\frac{x}{\sqrt2}$. On the second no paper lies.

Each point of the plane is a sum of two points, one on each line. Two folds multiply both by $\lambda^2 = \frac12$. So they halve everything, and no line changes.
:::

Now cut instead of folding. From a sheet with the sides $x \ge y$ cut off a square with the side $y$. The rest has the sides $y$ and $x - y$. Or do the opposite: put a square on the long side, so that the sides become $x + y$ and $x$. Both can be tried in the piece above.

:::try squares
Which sheets keep their shape if one cuts off a square, and which if one adds one? The answers are the same sheet. But if one starts with another sheet, one sees a great difference. Explain it.
+++ A hint
The two maps undo each other. What do they do with the two kept lines?
+++ Another hint
Write the sheet as a sum of two points on the kept lines, and multiply by the factors.
+++ Ours
Adding is $A(x, y) = (x + y, x)$. From $x + y = \lambda x$ and $x = \lambda y$ comes $\lambda^2 = \lambda + 1$. So $\lambda$ is $\varphi = \frac{1 + \sqrt5}2 \approx 1.618$ or $-\frac1\varphi \approx -0.618$. The first line has the sheets with the ratio $\varphi$, and the second has no sheets. Cutting is the inverse $C(x, y) = (y, x - y)$. It keeps the same lines with the factors $\frac1\varphi$ and $-\varphi$.

Let a sheet be $p + q$ with $p$ on the first line and $q$ on the second. If one adds squares, $p$ is stretched by $1.618$ each time, and $q$ shrinks by $0.618$. Soon only $p$ counts, and *every* sheet comes as near to the ratio $\varphi$ as one likes. If one cuts squares off, $p$ shrinks and $q$ grows. So every sheet runs away from $\varphi$, however near it was. After a few cuts the side $x - y$ that is left is longer than $y$, and the pattern breaks off. Only for the exact sheet it goes on for ever.
:::

So one learns two things from the kept lines. They show what stays the same. And if there are enough of them, they also show what happens to everything else, because every vector is a sum of vectors on them, and on each line the operator only multiplies by a number.

:::answer 0
A first answer, however rough. **Which lines and subspaces does an operator keep?**
:::

:::read R:dev.lin.invariant.lines.ten-times | Which lines does a map keep?
There the kept lines are found with the determinant, for a map that is done ten times.
:::

:::found
- A kept line is a shape that survives, and its points may move on it
- Folding keeps the ratio $\sqrt2$, and adding squares drives every sheet to the ratio $\varphi$
:::

# By chance
@ Must there be a kept line at all?

A quarter turn of the plane keeps no line through $0$. Is that an exception, or is it usual? Take an operator of the plane at random, and look.

But first we want to know what prevents a kept line. Write the table of $T$ as
$$\begin{pmatrix} a & b\\ c & d\end{pmatrix} = \begin{pmatrix} s & -w\\ w & s\end{pmatrix} + \begin{pmatrix} p & q\\ q & -p\end{pmatrix} .$$

:::try parts
Show that this is possible in exactly one way. What do the two parts do with the plane?
+++ Ours
We need $s + p = a$, $s - p = d$, $q - w = b$, $q + w = c$. So
$$s = \tfrac{a+d}2, \quad p = \tfrac{a-d}2, \quad q = \tfrac{b+c}2, \quad w = \tfrac{c-b}2 .$$
The first part multiplies each vector $v$ by $s$ and adds $w$ times the vector that one gets from $v$ by a quarter turn. So it turns everything by the same angle and stretches. The second part is a mirror that also stretches. With $m = \sqrt{p^2 + q^2}$ and $p = m\cos2\alpha$, $q = m\sin2\alpha$ it is the reflection in the line with the angle $\alpha$, multiplied by $m$.
:::

Each operator of the plane is a turn plus a mirror, both with a stretch. The turn wants to move all lines, in the same sense. The mirror moves some lines in one sense and others in the other sense, and it keeps two: the line of the mirror and the one at a right angle to it. Who wins?

:::piece turn
:::

*Pull the vector $v$ round the circle.* The other arrow is $Tv$. Find the directions in which both lie on one line. Then make the turn stronger. *What happens to the two kept lines?*

:::law Turn against mirror
Let $T$ be an operator of the real plane with the parts $s$, $w$ and $m$ as above. $T$ keeps a line if and only if $|w| \le m$. If $|w| < m$, there are exactly two kept lines, with the factors $s \pm \sqrt{m^2 - w^2}$. If $|w| = m \ne 0$, there is exactly one, and if $w = m = 0$, all lines are kept.
:::

:::try sine
Prove it. Let $v$ be the unit vector with the angle $\theta$.
+++ A hint
How large is the part of $Tv$ at a right angle to $v$? Calculate it for the turn and for the mirror.
+++ Ours
The turn gives $sv + w\,v'$, where $v'$ is $v$ after a quarter turn. The mirror takes $v$ to the vector with the angle $2\alpha - \theta$ and the length $m$. Against $v$ it has the angle $2\alpha - 2\theta$. So it is $m\cos(2\alpha - 2\theta)\,v + m\sin(2\alpha - 2\theta)\,v'$. Together
$$Tv = \bigl(s + m\cos2(\alpha - \theta)\bigr)v + \bigl(w + m\sin2(\alpha - \theta)\bigr)v' .$$
The line of $v$ is kept exactly if the second bracket is $0$, so if $m\sin2(\alpha - \theta) = -w$. If $|w| > m$, this is impossible. If $|w| < m$, then the sine has a value between $-1$ and $1$ that it takes at two angles within one period, so $2(\alpha - \theta)$ is one of two angles, and $\theta$ is fixed up to half a turn for each. That is two lines. For the cosine one has $m^2\cos^2 = m^2 - w^2$, with a different sign for the two lines. If $|w| = m \ne 0$, there is one angle. If $w = m = 0$, the bracket is always $0$.
:::

So it is decided by a comparison of two numbers. Now to chance. Choose the four entries $a, b, c, d$ independently, each by the bell curve with the density $\frac1{\sqrt{2\pi}}e^{-t^2/2}$.

:::piece chance
:::

*Throw many operators.* Each one is a point on a ball, and the golden ones keep a line. *Towards which share does it go?*

:::try oneoversqrt
Show that an operator of the plane chosen in this way keeps a line with the chance $\frac1{\sqrt2}$, so in about $71$ of $100$ cases.
+++ A hint
The density of $(a, b, c, d)$ depends only on $a^2 + b^2 + c^2 + d^2$. Therefore it does not notice any turning of the space of four dimensions.
+++ Another hint
So $(p, q, w)$ points in a random direction of space, without any preference. Which part of the ball belongs to $w^2 \le p^2 + q^2$? [The height of a random point on a ball is fair](https://en.wikipedia.org/wiki/On_the_Sphere_and_Cylinder): slices of a ball with equal thickness have equal surface.
+++ Ours
The four numbers $\sqrt2s$, $\sqrt2p$, $\sqrt2q$, $\sqrt2w$ are $\frac{a+d}{\sqrt2}$, $\frac{a-d}{\sqrt2}$, $\frac{b+c}{\sqrt2}$, $\frac{c-b}{\sqrt2}$. Their squares have the sum $a^2 + b^2 + c^2 + d^2$, and one gets them from $(a, b, c, d)$ by a linear map that keeps lengths. The density of $(a, b, c, d)$ is a product of four bell curves, $\frac1{4\pi^2}e^{-(a^2+b^2+c^2+d^2)/2}$, and depends only on the length. So the four new numbers again have four independent bell curves. Then the direction of $(p, q, w)$ is equally distributed over the whole ball.

On the unit ball $w^2 \le p^2 + q^2 = 1 - w^2$ means $|w| \le \frac1{\sqrt2}$. This is the zone between the heights $-\frac1{\sqrt2}$ and $\frac1{\sqrt2}$. As equal thickness means equal surface, it has the share $\frac1{\sqrt2}$ of the ball.
:::

So for an operator of the plane to keep a line is usual, but not certain. For larger tables the question becomes different. Alan Edelman [found in 1997](https://math.mit.edu/~edelman/publications/probability_random.pdf) that a random real table with $n$ rows has only real factors with the chance $2^{-n(n-1)/4}$. For $n = 2$ this is our number. For $n = 3$ it is already only $\frac1{2\sqrt2}$, and for $n = 10$ less than one in five million. But *one* kept line there may be all the same.

:::found
- An operator of the real plane is a turn plus a mirror, and it keeps a line if the turn is not the stronger of the two
- With entries from the bell curve the chance for this is $\frac1{\sqrt2}$
:::

# Where the turns run out
@ When is there certainly a kept line?

Hold a ball by its centre and turn it about some axis, then about another one, and so on. However often you do this, at the end one single turn about one axis would have brought it there. In the plane nothing like this is true. Why in space?

:::try oddline
Let $n$ be odd. Show that each operator on a real space of dimension $n$ keeps a line.
+++ A hint
For which numbers $\lambda$ does $T - \lambda$ have a vector $v \ne 0$ that it makes zero? What kind of function of $\lambda$ is $\det(T - \lambda)$?
+++ Ours
$\det(T - \lambda)$ is a polynomial in $\lambda$ of degree $n$ with the highest term $(-1)^n\lambda^n = -\lambda^n$. For large positive $\lambda$ it is negative, for large negative $\lambda$ it is positive. In between it has a zero. There $T - \lambda$ is not one to one, so there is $v \ne 0$ with $Tv = \lambda v$.
:::

So a turned ball keeps a line. That it also has an *axis*, whose points do not move at all, takes one line more.

:::try axis
Let $n$ be odd, let $T$ keep all lengths, so that $T^{\mathsf T}T = 1$, and let $\det T = 1$. Show that $Tv = v$ for some $v \ne 0$.
+++ A hint
$T - 1 = T(1 - T^{\mathsf T})$.
+++ Ours
As $TT^{\mathsf T} = 1$, the hint is right. So $\det(T - 1) = \det T \cdot \det(1 - T^{\mathsf T}) = \det(1 - T)$, because reflecting a table does not change its determinant. But $\det(1 - T) = (-1)^n\det(T - 1) = -\det(T - 1)$. So $\det(T - 1) = 0$.
:::

The proof for [a kept line in odd dimension](A:lin.invariant.real) rests on one property of real numbers: a polynomial of odd degree has a zero. Let us see how far this single fact carries.

Take two operators $S$ and $T$ on the same space of odd dimension. Each keeps a line. Do they keep a *common* line? In general they do not. Two turns of space about different axes have different axes. But if $ST = TS$, they do. Even more, we prove it for any odd dimension in one go with a statement that will be used again with other numbers in the place of $2$.

:::law One line for all
Let $K$ be a field and $d \ge 2$ a whole number. Suppose that each operator on each space over $K$ whose finite dimension is not divisible by $d$ keeps a line. Then on each such space any finite number of operators that commute with one another keep a common line.
:::

:::try common
Prove it. Let $T_1, \dots, T_r$ commute, and let $\lambda$ be a factor of $T_r$. Look at the space $W$ of all $v$ with $T_rv = \lambda v$, and at the space $Z$ of all $T_rv - \lambda v$.
+++ A hint
Show that all the operators keep $W$, and that they keep $Z$. What is the sum of the two dimensions?
+++ Ours
We use induction on the number $r$ and, for a fixed $r$, on the dimension $n$ of the space $V$. For $r = 1$ it is the assumption.

Let $r \ge 2$. Put $N = T_r - \lambda$. It commutes with all $T_i$. If $Nv = 0$, then $NT_iv = T_iNv = 0$, so $T_i$ keeps $W$. And $T_iNv = NT_iv$ lies in $Z$, so $T_i$ keeps $Z$ as well. We have $\dim W + \dim Z = n$. As $n$ is not divisible by $d$, one of the two dimensions is not divisible by $d$ either, and in particular it is not $0$.

If $W$ is not the whole space, both $W$ and $Z$ are smaller than $V$, because $W \ne 0$. So on the one whose dimension is not divisible by $d$ there is a common kept line, by induction on the dimension. If $W$ is the whole space, then $T_r$ multiplies everything by $\lambda$ and keeps every line. Then a common line for $T_1, \dots, T_{r-1}$ will do, and there is one by induction on $r$.
:::

:::try twocommute
Real spaces of odd dimension satisfy this with $d = 2$. Give two commuting operators of the real plane without a common kept line. And show that the word "commute" cannot be left out in dimension $3$.
+++ Ours
In the plane take a quarter turn twice as $S = T$. It commutes with itself and keeps no line.

In space take a quarter turn about the $z$ axis and one about the $x$ axis. A quarter turn about an axis keeps only this axis. For let $u$ lie on the axis and $w$ at a right angle to it. Then $u + w$ goes to $u + w'$ with $w'$ at a right angle to $w$. If $u + w' = \lambda(u + w)$, then $w' = \lambda w$, so $w = 0$. So there is no common line.
:::

Now the surprise. *Complex* numbers have been left aside so far. Over them everybody knows that each polynomial has a zero, and so each operator on a space of finite dimension, not $0$, keeps a line. The theorem on polynomials is [more than two hundred years old](A:ana.complex.fundamental-algebra), and its usual proofs need a good deal of analysis. Harm Derksen [found in 2003](https://math.berkeley.edu/~ribet/110/f03/derksen.pdf) that our small law about common lines gives it almost for nothing. All one needs of the real numbers is that odd polynomials have zeros, and that positive numbers have square roots.

:::law Over the complex numbers there is always one
Each operator on a complex space of finite dimension $n \ge 1$ keeps a line.
:::

We write operators as tables with $n$ rows. First let $n$ be odd. For a complex table $B$ let $B^*$ be the one that arises if one reflects it in the diagonal and replaces each entry by its conjugate. The tables with $B^* = B$ are called *hermitian*.

:::try hermitian
The hermitian tables with $n$ rows form a *real* space. What is its dimension? Show that for each complex table $A$
$$L_1(B) = \tfrac12(AB + BA^*), \qquad L_2(B) = \tfrac1{2i}(AB - BA^*)$$
are two operators on this space, and that they commute.
+++ A hint
$(XY)^* = Y^*X^*$.
+++ Ours
On the diagonal stand $n$ real numbers, and above it $\frac{n(n-1)}2$ complex ones that fix those below. So the dimension is $n + n(n - 1) = n^2$.

If $B^* = B$, then $(AB + BA^*)^* = BA^* + AB$, so $L_1(B)$ is hermitian. And $(AB - BA^*)^* = BA^* - AB$. Since $\frac1{2i}$ changes its sign as well under conjugation, $L_2(B)$ is hermitian too. Both are real linear.

The maps $B \mapsto AB$ and $B \mapsto BA^*$ commute, because it does not matter on which side one multiplies first. So combinations of these two maps commute too.
:::

:::try oddcomplex
Conclude that $A$ keeps a line if $n$ is odd.
+++ A hint
$L_1(B) + iL_2(B) = AB$.
+++ Ours
With $n$ also $n^2$ is odd. So $L_1$ and $L_2$ have a common kept line: there is a hermitian $B \ne 0$ with $L_1(B) = \lambda B$ and $L_2(B) = \mu B$, where $\lambda$ and $\mu$ are real. Then
$$AB = L_1(B) + iL_2(B) = (\lambda + i\mu)B .$$
So $A$ multiplies each column of $B$ by $\lambda + i\mu$, and one of the columns is not $0$.
:::

Now for even $n$. We go up step by step by the number of times that $2$ divides $n$. Suppose that each operator on a complex space keeps a line if its dimension is not divisible by $2^{k-1}$, where $k \ge 2$. For $k = 2$ we have just proved this. Let $n$ be divisible by $2^{k-1}$, but not by $2^k$.

:::try evencomplex
Take the space of all complex tables $B$ with $B^{\mathsf T} = -B$, and on it $L_1(B) = AB + BA^{\mathsf T}$ and $L_2(B) = ABA^{\mathsf T}$. Show that they have a common kept line. Then show that there is a vector $v \ne 0$ with $(A^2 - \lambda A + \mu)v = 0$ for some $\lambda$ and $\mu$.
+++ A hint
How often does $2$ divide the dimension of this space?
+++ Another hint
Let $L_1(B) = \lambda B$ and $L_2(B) = \mu B$. Put $BA^{\mathsf T} = \lambda B - AB$ into the second equation.
+++ Ours
If $B^{\mathsf T} = -B$, then $(AB + BA^{\mathsf T})^{\mathsf T} = -BA^{\mathsf T} - AB$ and $(ABA^{\mathsf T})^{\mathsf T} = -ABA^{\mathsf T}$. So both maps lead into the space. They commute: both orders give $A^2BA^{\mathsf T} + ABA^{\mathsf T}A^{\mathsf T}$.

The dimension is $\frac{n(n-1)}2$, one number for each place above the diagonal. Since $n - 1$ is odd, $2$ divides it once less than $n$. So it is not divisible by $2^{k-1}$. By the assumption and the law on common lines there is a $B \ne 0$ with $AB + BA^{\mathsf T} = \lambda B$ and $ABA^{\mathsf T} = \mu B$. Then
$$\mu B = A(BA^{\mathsf T}) = A(\lambda B - AB), \quad\text{so}\quad (A^2 - \lambda A + \mu)B = 0 .$$
For $v$ take a column of $B$ that is not $0$.
:::

:::try finish
Finish the proof. Which property of the complex numbers do you need, and where does it come from?
+++ A hint
Write $t^2 - \lambda t + \mu = (t - \alpha)(t - \beta)$.
+++ Ours
Quadratic equations can be solved over the complex numbers if each complex number has a square root. And it has one: for $x + iy$ take $\sqrt{\frac{r + x}2} \pm i\sqrt{\frac{r - x}2}$ with $r = \sqrt{x^2 + y^2}$ and the suitable sign. This needs only square roots of numbers that are not negative.

So $(A - \alpha)(A - \beta)v = 0$. If $(A - \beta)v = 0$, then $A$ keeps the line of $v$. Otherwise $u = (A - \beta)v$ is not $0$ and $Au = \alpha u$. In both cases $A$ keeps a line. So the claim holds if the dimension is not divisible by $2^k$. In this way one reaches every $n \ge 1$, since $2^k > n$ for some $k$.
:::

And the theorem on polynomials comes back from it. For a polynomial $f$ of degree $n \ge 1$ take the space of the remainders of polynomials on division by $f$. It has dimension $n$, and multiplying by $t$ is an operator on it. So there are $\lambda$ and a polynomial $g \ne 0$ of degree less than $n$ for which $(t - \lambda)g$ is divisible by $f$. The degree of $(t - \lambda)g$ is at most $n$, so it is $f$ times a number that is not $0$. Hence $f(\lambda) = 0$.

It is usually told the other way round: polynomials have zeros, and *therefore* operators have kept lines. Here operators on the space of tables, which commute because left and right do not disturb each other, give the zeros of the polynomials.

:::read R:dev.lin.invariant.field.quarter-turn | What does an eigenvalue depend on?
There one sees how the same table has kept lines over one field and none over another.
:::

:::answer 1
**Which lines and subspaces does an operator keep?** What do you say now? When can one be sure of a line, and what can prevent it?
:::

:::found
- In odd real dimension each operator keeps a line, and operators that commute keep a common one
- Over the complex numbers each operator on a space of finite dimension, not $0$, keeps a line
- This gives back the theorem that each polynomial of degree at least $1$ has a complex zero
:::

# What one may forget
@ When can one leave something out?

There are $n$ balls in two boxes. In each step one of the balls is chosen by chance, each with the same chance, and it changes its box. Paul and Tatiana Ehrenfest [invented this game](https://en.wikipedia.org/wiki/Ehrenfest_model) in 1907. It was meant to explain why heat spreads and does not gather again, although every single step can be taken back.

:::piece urns
:::

*Take steps.* Four hundred games are played at the same time, each with $20$ balls, and at the beginning all balls are on the left. The bars show in how many games a given number of balls is on the left.

With $n$ balls there are $2^n$ states, because each ball can be on the left or on the right. For a hundred balls that is a number with thirty one digits. Nobody can calculate with a table of this size. But nobody does it. One asks only how *many* balls are on the left, and there are $n + 1$ answers.

Why is one allowed to do so? If one forgets half of a situation, one cannot in general say how the other half goes on.

:::try notforget
Three rooms lie in a row, $1$, $2$, $3$. In each step one goes to a neighbouring room, and from room $2$ to either side with the chance $\frac12$. Somebody notes only whether you are in room $3$ or not. Can they say with which chance you will be there after the next step?
+++ Ours
No. If you are not in room $3$, you are in room $1$ or in room $2$. From $1$ the chance is $0$, from $2$ it is $\frac12$. What was forgotten matters.
:::

To see this as a question on operators, let a walker go from state to state, from $x$ to $y$ with the chance $p(x, y)$. For each function $f$ on the states let $Tf(x)$ be the mean of $f$ after one step from $x$:
$$Tf(x) = \sum_y p(x, y)f(y) .$$
$T$ is an operator on the space of all functions, and $T^mf(x)$ is the mean after $m$ steps.

:::law What may be forgotten
Let the finitely many states be divided into classes. The following are equivalent.

- For all classes $C$ and $D$ the chance to go from $x$ into $D$ is the same for all $x$ in $C$.
- $T$ keeps the space of all functions that are constant on each class.
:::

:::try classes
Prove it.
+++ A hint
Let $1_D$ be the function that is $1$ on $D$ and $0$ elsewhere. What is $T1_D$?
+++ Ours
$T1_D(x)$ is the sum of $p(x, y)$ over $y$ in $D$, so the chance to go from $x$ into $D$. The first statement says that all functions $T1_D$ are constant on the classes. The functions $1_D$ form a basis of the space of all functions that are constant on the classes. So $T$ keeps the space exactly if it maps each of them into it.
:::

So *one may forget what distinguishes the members of a class if and only if a subspace is kept.* For the balls the classes consist of all states with the same number of balls on the left. From a state with $k$ balls on the left one gets to $k - 1$ with the chance $\frac kn$ and to $k + 1$ with the chance $\frac{n-k}n$. Only $k$ matters, and the operator on $2^n$ states becomes [one on $n + 1$](A:prob.chains.eg-ehrenfest).

One can forget even more, or something else. Let $x_i = 1$ if the ball $i$ is on the left, and $x_i = -1$ if it is on the right. These are $n$ functions on the states.

:::try oneball
What does $T$ do with the function $x_i$? And with the surplus $s = x_1 + \dots + x_n$, the number on the left minus the number on the right? After how many steps has the mean of the surplus fallen to half, for a hundred balls?
+++ Ours
With the chance $\frac1n$ the ball $i$ is chosen, and $x_i$ changes its sign. Otherwise it stays. So $Tx_i = \bigl(1 - \frac1n\bigr)x_i - \frac1nx_i = \bigl(1 - \frac2n\bigr)x_i$. The line of $x_i$ is kept. All have the same factor, so $Ts = \bigl(1 - \frac2n\bigr)s$.

After $m$ steps the mean is $\bigl(1 - \frac2n\bigr)^ms$. For $n = 100$ we have $0.98^{34} = 0.503$ and $0.98^{35} = 0.493$, so it takes about $34$ steps.
:::

:::try allfunctions
Find all factors of $T$, and a basis of the space of all functions, in which each member spans a kept line. What is $T$ doing with the product $x_1x_2$?
+++ A hint
For a set $M$ of balls take the product of all $x_i$ with $i$ in $M$.
+++ Ours
Let $x_M$ be this product, and $x_M = 1$ for the empty set. If a ball from $M$ changes its box, $x_M$ changes its sign, otherwise it stays. So
$$Tx_M = \Bigl(1 - \frac{2|M|}n\Bigr)x_M .$$
There are $2^n$ sets $M$, and that is the dimension of the space. The functions $x_M$ are independent: if one multiplies two different ones and adds over all states, the result is $0$, because there is a ball that occurs in only one of them, and changing it reverses the sign. If one multiplies one by itself, the sum is $2^n$. So from $\sum c_Mx_M = 0$ one gets $c_M = 0$, if one multiplies by $x_M$ and adds.

So the factors are $1, 1 - \frac2n, 1 - \frac4n, \dots, -1$.
:::

So the large operator is completely known, without any table. Each factor except $1$ and $-1$ says how fast some piece of knowledge about the beginning fades. The factor $-1$ belongs to the product of all $x_i$. It never fades: it tells whether the number of balls on the left is even, and this changes with each step. So if one begins with an even number on the left, it is even after every even number of steps, for ever. In the piece every second bar is empty.

Here is the other side of the same thing. If $T$ keeps a subspace $U$ of $V$, one can look at $U$ alone. But one can also look at $V$ and *not notice* $U$: two vectors count as the same if their difference lies in $U$. That works because then $Tv$ and $Tv'$ also differ only by a vector from $U$. [In a table](A:lin.invariant.blocks) this is the block of zeros, and the factors of $T$ are those on $U$ and those on $V$ without $U$, together.

:::read R:dev.lin.invariant.blocks.deck-of-cards | What does a kept subspace look like in the matrix?
There one watches a single card while the whole deck is shuffled.
:::

:::found
- One may forget what distinguishes the members of each class exactly if the functions that are constant on classes form a kept subspace
- For $n$ balls in two boxes all kept lines can be written down, one for each set of balls
:::

# A ladder
@ What if one space is kept inside another?

A hundred fish live in a pond, and never more or fewer. Some are red, the others are blue. Each year all of them die after they have laid eggs, and a hundred new ones grow up. Each new fish has one parent, which is any of the old ones with the same chance, independently of the others, and it has the colour of its parent. What becomes of the colours?

:::piece drift
:::

*Let the years go by.* Here there are $20$ fish, half of them red at the beginning, and $200$ such ponds. *What happens in all of them sooner or later? And what does the second number do?*

This is a model for [the chance in heredity](https://en.wikipedia.org/wiki/Genetic_drift), named after Sewall Wright and Ronald Fisher. Let there be $N$ fish, and $x$ of them red. Each new fish is red with the chance $\frac xN$. So for a function $f$ on $\{0, 1, \dots, N\}$ the mean of $f$ after one year is
$$Tf(x) = \sum_{j=0}^N\binom Nj\Bigl(\frac xN\Bigr)^j\Bigl(1 - \frac xN\Bigr)^{N-j}f(j) .$$
This table has no zeros at all except in two rows. To find its kept lines looks hopeless.

:::try redmean
Show without calculation that $T1 = 1$ and $Tx = x$. Then show that $T$ multiplies the function $x(N - x)$ by $1 - \frac1N$.
+++ A hint
$x(N - x)$ is the number of pairs of a red and a blue fish. Take two particular fish of the new year. When can they have different colours?
+++ Ours
The mean of the number $1$ is $1$. Each of the $N$ new fish is red with the chance $\frac xN$, so the mean number of red ones is $x$.

Look at the first place and the second place in the new year. The fish there are red and blue, in this order, only if they have different parents. This has the chance $1 - \frac1N$. And if the parents are different, they are any two different old fish, all ordered pairs with the same chance. So the chance that the first is red and the second blue is $\bigl(1 - \frac1N\bigr)\frac{x(N-x)}{N(N-1)}$. The same holds for each of the $N(N-1)$ ordered pairs of places. Add over all of them: the mean number of pairs is $\bigl(1 - \frac1N\bigr)x(N-x)$.
:::

So the variety in the pond is lost at a rate that depends only on the number of fish: in each year the $N$th part on average. And the calculation has a pattern that goes further. Instead of two places take $k$ places, and ask whether all of them are red. Let
$$x_{(k)} = x(x-1)(x-2)\cdots(x-k+1) ,$$
the number of ways to choose $k$ different red fish one after the other, with $x_{(0)} = 1$.

:::law Different parents
For $0 \le k \le N$
$$T\,x_{(k)} = \Lambda_k\,x^k, \qquad \Lambda_k = \Bigl(1 - \frac1N\Bigr)\Bigl(1 - \frac2N\Bigr)\cdots\Bigl(1 - \frac{k-1}N\Bigr) .$$
$\Lambda_k$ is the chance that $k$ new fish have $k$ different parents, and $\Lambda_0 = \Lambda_1 = 1$.
:::

:::try parents
Prove it.
+++ A hint
How many ordered choices of $k$ different places are there in the new year, and with which chance do they all become red?
+++ Ours
There are $N(N-1)\cdots(N-k+1)$ ways to choose $k$ different places one after the other. Each of these fish is red with the chance $\frac xN$, independently of the others, so all of them with the chance $\frac{x^k}{N^k}$. $T x_{(k)}$ is the mean number of choices for which all are red, so $\frac{N(N-1)\cdots(N-k+1)}{N^k}x^k$. And the fraction is $\Lambda_k$: it is the product of $\frac NN$, $\frac{N-1}N$, and so on, the chance that the second fish does not have the parent of the first, the third neither that of the first nor that of the second, and so on.
:::

Now no line has been kept. But something else is. Let $V_k$ be the space of all functions that one can write as polynomials of degree at most $k$. Both $x_{(k)}$ and $x^k$ are polynomials with the highest term $x^k$. So $T$ maps $V_k$ into itself, for each $k$. That is a whole ladder of kept spaces, one in the other:
$$V_0 \subset V_1 \subset V_2 \subset \dots \subset V_N ,$$
and each has one dimension more than the one before. $V_N$ consists of all functions on $0, 1, \dots, N$.

:::law A ladder shows the factors
Let $T$ be an operator on a space $V$ of dimension $n$ over a field. Let it keep spaces $0 = W_0 \subset W_1 \subset \dots \subset W_n = V$ with $\dim W_k = k$. Then for each $k \ge 1$ there is exactly one number $\delta_k$ for which $Tw - \delta_kw$ lies in $W_{k-1}$ for all $w$ in $W_k$. The factors of the lines that $T$ keeps are exactly the numbers $\delta_1, \dots, \delta_n$.
:::

:::try ladder
Prove it.
+++ A hint
If one does not notice $W_{k-1}$, then $W_k$ is a line.
+++ Another hint
Let $Tv = \lambda v$ with $v \ne 0$, and take the first $W_k$ that contains $v$. For the other direction ask whether $T - \delta_k$ can be one to one on $W_k$.
+++ Ours
Choose $w_k$ in $W_k$ outside $W_{k-1}$. Each vector in $W_k$ is $cw_k + u$ with $u$ in $W_{k-1}$. So $Tw_k = \delta_kw_k + u_k$ with exactly one $\delta_k$. For $w = cw_k + u$ then $Tw - \delta_kw = cu_k + Tu - \delta_ku$ lies in $W_{k-1}$. Another number would not do for $w_k$.

If $Tv = \lambda v$ and $v \ne 0$, let $W_k$ be the first space of the ladder that contains $v$. Then $(\lambda - \delta_k)v$ lies in $W_{k-1}$, but $v$ does not. So $\lambda = \delta_k$.

Conversely $T - \delta_k$ maps $W_k$ into the smaller space $W_{k-1}$. So it is not one to one, and there is $v \ne 0$ with $Tv = \delta_kv$.
:::

[In a basis that fits the ladder](A:lin.invariant.flag) the table of $T$ is a triangle, and the numbers $\delta_k$ stand on its diagonal. For the fish we have found the factors: $Tx_{(k)} = \Lambda_kx^k$ differs from $\Lambda_kx_{(k)}$ by a polynomial of lower degree. So they are $1, 1, 1 - \frac1N, \bigl(1 - \frac1N\bigr)\bigl(1 - \frac2N\bigr), \dots$, down to $\Lambda_N = \frac{N!}{N^N}$.

:::try endcolour
Show with these factors that in the end all fish have the same colour with a chance that comes as near to $1$ as one likes. With which chance are they all red, if $x$ were red at the beginning?
+++ A hint
How many lines with factor $1$ do you know already? Is there a basis of vectors on kept lines?
+++ Another hint
Let $f$ be $1$ at $N$ and $0$ elsewhere. Then $T^mf(x)$ is the chance that all are red after $m$ years.
+++ Ours
Let $N \ge 2$. The numbers $\Lambda_1 > \Lambda_2 > \dots > \Lambda_N$ are all different, and for each there is a kept line. The factor $1$ has even two, those of the functions $1$ and $x$. Together these are $N + 1$ vectors, and [vectors with different factors are independent](A:lin.invariant.multiplicity). So they form a basis.

Write $f = a + bx + g$, where $g$ is a sum of vectors whose factors are less than $1$. Then $T^mf = a + bx + T^mg$, and $T^mg$ tends to $0$ everywhere. At $x = 0$ and $x = N$ nothing ever changes, so $T^mf(0) = 0$ and $T^mf(N) = 1$ for all $m$. Hence $a = 0$ and $b = \frac1N$. So the chance to be all red tends to $\frac xN$.

By the same argument, the chance to be all blue tends to $\frac{N-x}N$, and the sum of the two is $1$.
:::

So everything that is special about this operator was visible in the polynomials. It is not that $T$ keeps lines that one could guess. It keeps a ladder that one can guess, and from the ladder the lines follow.

:::read R:dev.lin.invariant.flag.point-line-plane | Which triangles can be reached?
There one sees for which operators such a ladder exists.
:::

:::answer 2
**Which lines and subspaces does an operator keep?** And what is a kept subspace good for, if one cannot find any line?
:::

:::found
- In the pond the polynomials of degree at most $k$ form a kept space for each $k$
- A ladder of kept spaces shows all factors, even if one does not know the kept lines
- The colour that wins does so with a chance equal to its share at the beginning
:::

# Nothing beside it
@ How many kept subspaces are there?

The operator with the table $\begin{pmatrix} 1 & 1\\ 0 & 1\end{pmatrix}$ pushes each point $(x, y)$ to the side by $y$. It keeps the line $y = 0$. And no other: a point with $y \ne 0$ moves sideways, and so it leaves its line through $0$. So the kept line [has no partner](A:lin.invariant.false-complement), no second kept line that completes it to the plane.

So the number of kept subspaces says something about the operator. Let us count them. So that there are finitely many, we calculate modulo $2$, with $1 + 1 = 0$, in the space of all columns with four entries $0$ or $1$. It has $16$ vectors, $15$ lines through $0$ with one further vector each, $35$ planes, and $15$ spaces of dimension three.

:::piece count
:::

*Press the entries of the table to change them.* Below stands how many subspaces of each dimension the operator keeps. *What do you notice, whatever the table is?*

:::law As many from below as from above
Let $T$ be an operator on a space of dimension $n$ over a finite field. For each $k$ with $0 \le k \le n$ it keeps as many subspaces of dimension $k$ as of dimension $n - k$.
:::

Why should it be so? Nothing leads from a particular kept line to a particular kept space of dimension three. Only the numbers agree.

The reason is a second operator. A space $U$ of columns can be described by its vectors, and also by its equations. An equation $a_1x_1 + \dots + a_nx_n = 0$ is a row $a = (a_1, \dots, a_n)$, and the rows that are $0$ on all of $U$ form a space $U^\circ$.

:::try equations
Let $U$ have dimension $k$. Which dimension has $U^\circ$? Show that $T$ keeps $U$ if and only if $a \mapsto aT$ keeps $U^\circ$, where $aT$ is the row times the table.
+++ A hint
$(aT)u = a(Tu)$.
+++ Ours
For $a$ to be zero on $U$ one has to satisfy $k$ independent linear equations for the $n$ entries of $a$, one for each vector of a basis of $U$. So $U^\circ$ has the dimension $n - k$.

Let $T$ keep $U$, and let $a$ be in $U^\circ$. For $u$ in $U$ then $(aT)u = a(Tu) = 0$, since $Tu$ lies in $U$. So $aT$ is in $U^\circ$. Conversely let $U^\circ$ be kept, and $u$ in $U$. For all $a$ in $U^\circ$ we have $a(Tu) = (aT)u = 0$. But $U$ consists of all columns that satisfy the equations in $U^\circ$: these form a space that contains $U$ and has the dimension $n - (n - k) = k$. So $Tu$ lies in $U$.
:::

So the subspaces of dimension $k$ that $T$ keeps correspond one to one to the spaces of rows of dimension $n - k$ that $a \mapsto aT$ keeps. If one writes rows as columns, this is the operator with the table $T^{\mathsf T}$, reflected in the diagonal. It remains to compare $T$ with $T^{\mathsf T}$. And [every table is similar to its reflection](A:lin.second.transpose): $T^{\mathsf T} = PTP^{-1}$ with some $P$ that has an inverse. So $W$ is kept by $T$ exactly if $PW$ is kept by $T^{\mathsf T}$, and the numbers agree.

:::try lineplane
For lines and the spaces of dimension $n - 1$ one can do without this theorem. Show over any field: the kept spaces of dimension $n - 1$ are given by the rows $a \ne 0$ with $aT = \lambda a$, and for each $\lambda$ the space of these rows has the same dimension as the space of all columns $v$ with $Tv = \lambda v$. What follows for a real operator in odd dimension?
+++ A hint
Rows and columns have the same rank.
+++ Ours
A space of dimension $n - 1$ is given by one row $a \ne 0$, which is fixed up to a factor. By the last task it is kept exactly if the line of $a$ is kept, so if $aT = \lambda a$. The rows with $a(T - \lambda) = 0$ form a space whose dimension is $n$ minus the rank of $T - \lambda$. The columns with $(T - \lambda)v = 0$ form one of the same dimension.

So an operator keeps a line exactly if it keeps a space of dimension $n - 1$. Each operator of real space with three dimensions therefore keeps not only a line but also a plane through $0$.
:::

How many kept subspaces can there be at all? If $T$ multiplies all vectors by the same number, it keeps every one. Here are the two most economical cases.

:::try economical
(a) Let $T$ have $n$ kept lines with different factors on a space of dimension $n$. Show that it keeps exactly $2^n$ subspaces. (b) Show that the derivative on the real polynomials of degree less than $n$ keeps exactly $n + 1$ subspaces.
+++ A hint
For (a): let $U$ be kept and $u = u_1 + \dots + u_n$ in $U$, with $u_i$ on the line $i$. Show that each $u_i$ lies in $U$.
+++ Another hint
For (b): which polynomials does $U$ contain together with a polynomial of degree $k$?
+++ Ours
(a) The lines span the space, since [vectors with different factors are independent](A:lin.invariant.multiplicity). Any sum of some of the lines is kept, and that makes $2^n$ subspaces, all different. There are no others. Let $U$ be kept and $u = u_1 + \dots + u_n$ in $U$. Apply $T - \lambda_j$ for all $j \ne i$, one after the other. This removes all parts except $u_i$, which is multiplied by the product of all $\lambda_i - \lambda_j$, and this is not $0$. So $u_i$ lies in $U$. Therefore $U$ is the sum of those lines of which it contains a vector other than $0$.

(b) Let $U \ne 0$ be kept and $k$ the largest degree that occurs in $U$. If $f$ in $U$ has degree $k$, then $f, f', f'', \dots, f^{(k)}$ have the degrees $k, k-1, \dots, 0$ and lie in $U$. They span all polynomials of degree at most $k$. So $U$ is this space. With $U = 0$ that makes $n + 1$.
:::

In case (b) the subspaces stand in one single ladder, and none of them except $0$ and the whole space has a partner. In case (a) each has one. What decides this? Here is a case in which one can be sure.

:::try averaging
Let $T^m = 1$ for some $m \ge 1$, on a real space of finite dimension. Show that for each kept subspace $U$ there is a kept subspace $W$ such that each vector is $u + w$ in exactly one way, with $u$ in $U$ and $w$ in $W$.
+++ A hint
Choose some projection $P$ onto $U$, without regard to $T$. Then make it fair.
+++ Ours
Choose a linear map $P$ with $Pu = u$ for $u$ in $U$ and with all $Pv$ in $U$: complete a basis of $U$ to one of the space, and map the added vectors to $0$. Now take the mean
$$Q = \frac1m\sum_{i=0}^{m-1}T^iPT^{-i} .$$
If $v$ is any vector, then $PT^{-i}v$ lies in $U$, and so does $T^iPT^{-i}v$. For $u$ in $U$ also $T^{-i}u = T^{m-i}u$ lies in $U$, so $T^iPT^{-i}u = u$ and $Qu = u$. And $TQT^{-1} = Q$, because this only shifts the sum by one place and $T^mPT^{-m} = P$.

Let $W$ be the space of all $v$ with $Qv = 0$. As $QTw = TQw = 0$ for $w$ in $W$, it is kept. Each $v$ is $Qv + (v - Qv)$, where the first lies in $U$ and the second in $W$. If $u + w = 0$, apply $Q$ and get $u = 0$.
:::

This is [a theorem on finite groups](A:ring.noncomm.maschke) in its simplest case. Over the real numbers no power of the push to the side is $1$, except the one with the exponent $0$. So there is no finite round of powers over which one could take the mean.

:::found
- Over a finite field as many subspaces of dimension $k$ are kept as of dimension $n - k$
- An operator can keep $2^n$ subspaces, or only $n + 1$ in one ladder
- If some power of a real operator is $1$, each kept subspace has a kept partner
:::

# One operator that contains all others
@ What happens if the space has no end?

In infinite dimension lines are no longer certain, even over the complex numbers. Take all lists of numbers $(a_0, a_1, a_2, \dots)$ and push each to the right, with a $0$ in front: $R(a_0, a_1, \dots) = (0, a_0, a_1, \dots)$.

:::try right
Show that $R$ keeps no line. Name infinitely many subspaces that it keeps. And what does the push to the left, $S(a_0, a_1, a_2, \dots) = (a_1, a_2, \dots)$, do?
+++ Ours
Let $Ra = \lambda a$. Then $0 = \lambda a_0$, and $a_{k-1} = \lambda a_k$ for $k \ge 1$. If $\lambda = 0$, then all $a_k = 0$. If $\lambda \ne 0$, then $a_0 = 0$, and from it $a_1 = 0$, and so on. So always $a = 0$.

But for each $k$ the lists that begin with $k$ zeros form a kept subspace. They form a ladder that goes down without end, and nothing except $0$ lies at its bottom.

For $S$ the equation $Sa = \lambda a$ means $a_{k+1} = \lambda a_k$. So for *each* number $\lambda$ there is exactly one kept line, that of $(1, \lambda, \lambda^2, \dots)$.
:::

In one direction there is no line at all, in the other direction there is one for each number. That does not look like the same kind of thing that one had in finite dimension. But the push to the left has one more property, which is hard to believe at first.

Let $T$ be any operator on any space $V$ over our field. For each $v$ look at the list of vectors
$$L(v) = (v, Tv, T^2v, T^3v, \dots) .$$

:::law One contains all
Let $T$ be an operator on a space $V$, and let $S$ be the push to the left on the space of all lists of vectors from $V$. Then $L$ is linear and one to one, $S$ keeps the space $L(V)$ of all lists $L(v)$, and $L(Tv) = S(L(v))$. The subspaces $U$ of $V$ that $T$ keeps correspond one to one to the subspaces of $L(V)$ that $S$ keeps, with $U$ belonging to $L(U)$.
:::

:::try contains
Prove it.
+++ Ours
$L$ is linear because each $T^k$ is, and one to one because $v$ is the first member of $L(v)$. If one pushes $L(v)$ to the left, one gets $(Tv, T^2v, \dots) = L(Tv)$. So $S$ keeps $L(V)$, and $S$ does there exactly what $T$ does in $V$, with other names. $TU \subseteq U$ means the same as $L(TU) \subseteq L(U)$, so as $S(L(U)) \subseteq L(U)$. And each subspace of $L(V)$ is $L(U)$ for exactly one $U$.
:::

All the operators that there are, the folding, the turn, the fish in the pond, are one single motion: pushing a list to the left. They differ only in the lists that one admits. So the question which subspaces an operator keeps has become a question about the kept subspaces of the pushing alone. With lists of *numbers* one gets even quite far.

:::try window
Suppose that there is a linear function $\varphi$ on $V$ with this property: if $\varphi(T^kv) = 0$ for all $k \ge 0$, then $v = 0$. Show that lists of numbers are enough. Find such a $\varphi$ for the folding of paper. Is there one for the operator $1$ on the plane?
+++ Ours
Let $l(v) = (\varphi(v), \varphi(Tv), \varphi(T^2v), \dots)$. It is linear, by assumption one to one, and $l(Tv) = S(l(v))$. So $T$ is the push to the left on the space of these lists.

For the folding $T(x, y) = (y, \frac x2)$ take $\varphi(x, y) = x$. The list is $x, y, \frac x2, \frac y2, \frac x4, \dots$, and if it is zero, then $x = y = 0$. So the folded sheets are the lists with the rule $a_{k+2} = \frac12a_k$. One sees only the long side each time, and it is enough.

For the operator $1$ the list is $\varphi(v), \varphi(v), \dots$, and every $\varphi$ on the plane is zero for some $v \ne 0$. So there is none.
:::

Gian-Carlo Rota [noticed in 1960](https://doi.org/10.1002/cpa.3160130309) that this also works where lengths matter. Let $V$ consist of lists of numbers for which the sum of squares is finite, as the spaces of quantum physics do. This is a Hilbert space.

:::try rota
Let the square of the length of a list of vectors be the sum of the squares of the lengths of its members. Suppose that $\|Tv\| \le q\|v\|$ for all $v$, with a number $q < 1$. Show that
$$\|v\| \le \|L(v)\| \le \frac{\|v\|}{\sqrt{1 - q^2}} .$$
What does this say about $L(V)$?
+++ Ours
$\|L(v)\|^2 = \|v\|^2 + \|Tv\|^2 + \|T^2v\|^2 + \dots$, and $\|T^kv\| \le q^k\|v\|$. So the sum is at least $\|v\|^2$ and at most $\|v\|^2(1 + q^2 + q^4 + \dots) = \frac{\|v\|^2}{1 - q^2}$.

So $L(V)$ lies in the space of all lists of vectors with a finite sum of squares, which is a Hilbert space itself. $L$ changes lengths at most by a fixed factor in both directions. So closed subspaces of $V$ correspond to closed subspaces of $L(V)$. In particular $L(V)$ is closed, because $V$ is complete.
:::

The condition on $q$ is no loss, since one can divide any operator with a bound by a large number, and it keeps the same subspaces. So if somebody has an operator on a Hilbert space that keeps no closed subspace except $0$ and everything, then the push to the left keeps a closed subspace $L(V)$ inside which it keeps nothing closed, except $0$ and $L(V)$ itself. Whether there are such operators was one of the great questions of this field for decades. In December 2026 [an example](https://hexagonmath.org/2612.00240v1) was posted, on a complex space, and Terence Tao [explained](https://arxiv.org/abs/2612.21477v2) how one could have found it.

:::found
- In infinite dimension an operator need not keep any line
- The push to the left on lists contains every operator, as its action on a kept subspace
:::

# Your turn
@ What stays when everything moves?

## Four problems

:::try everyone
**Too obliging.** An operator $T$ on a space of dimension $n \ge 2$ keeps *every* line. Show that it multiplies all vectors by the same number. Then show the same, if $n \ge 3$, for an operator that keeps every plane through $0$.
+++ A hint
Compare the factors of $v$, $w$ and $v + w$.
+++ Ours
Let $v$ and $w$ be independent, $Tv = \lambda v$, $Tw = \mu w$ and $T(v + w) = \nu(v + w)$. Then $\lambda v + \mu w = \nu v + \nu w$, so $\lambda = \nu = \mu$. If $v$ and $w \neq 0$ are dependent, they have the same factor anyway. So there is one factor for all.

Let $T$ keep all planes and $n \ge 3$. Each line is the intersection of two planes: for $v \ne 0$ choose $w$ and $z$ such that $v, w, z$ are independent, and take the planes of $v, w$ and of $v, z$. The intersection of two kept subspaces is kept. So all lines are kept.
:::

:::try ant
**The ant on the cube.** An ant sits on a corner of a cube. In each step it goes along one of the three edges at its corner, each with the chance $\frac13$. How many steps does it take on average to reach the opposite corner for the first time?
+++ A hint
What may one forget about the eight corners?
+++ Ours
Only the distance to the starting corner matters, measured in edges: $0$, $1$, $2$ or $3$. From a corner at the distance $1$ one edge leads back and two lead to the distance $2$, for each of these corners. At the distance $2$ two lead back and one leads to the goal. So the classes of corners with the same distance may be used.

Let $h_i$ be the mean number of steps from the distance $i$. That it is finite is clear, since from each corner the goal can be reached within three steps with a chance of at least $\frac1{27}$. Then $h_3 = 0$ and
$$h_0 = 1 + h_1, \quad h_1 = 1 + \tfrac13h_0 + \tfrac23h_2, \quad h_2 = 1 + \tfrac23h_1 .$$
Put the first and the third into the second: $h_1 = 1 + \frac13 + \frac13h_1 + \frac23 + \frac49h_1 = 2 + \frac79h_1$, so $h_1 = 9$. It takes $h_0 = 10$ steps on average.
:::

:::try evenchance
**Another chance.** Choose $a$, $b$, $c$, $d$ independently, each evenly between $-1$ and $1$. With which chance does the operator with this table keep a line of the real plane?
+++ A hint
It keeps one exactly if $(a - d)^2 + 4bc \ge 0$.
+++ Another hint
For half of all cases $bc \ge 0$. For the others you need the chance that $|bc| \le u^2$, where $u = \frac{|a - d|}2$.
+++ Ours
By the law on turn and mirror the condition is $w^2 \le p^2 + q^2$, so $(c - b)^2 \le (a - d)^2 + (b + c)^2$, and that is $(a-d)^2 + 4bc \ge 0$.

With the chance $\frac12$ the product $bc$ is not negative. Otherwise $|bc| \le u^2$ must hold. The numbers $|b|$ and $|c|$ are even between $0$ and $1$. For $0 < t \le 1$ the chance of $|bc| \le t$ is $t + \int_t^1\frac ts\,ds = t(1 - \log t)$. The number $u$ lies between $0$ and $1$ with the density $2(1 - u)$. So with $t = u^2$ the chance is
$$\int_0^1 2(1 - u)\,u^2(1 - 2\log u)\,du .$$
With $\int_0^1u^k\,du = \frac1{k+1}$ and $\int_0^1u^k\log u\,du = -\frac1{(k+1)^2}$ this is $2\bigl(\frac13 - \frac14\bigr) + 4\bigl(\frac19 - \frac1{16}\bigr) = \frac16 + \frac7{36} = \frac{13}{36}$.

Altogether $\frac12 + \frac12 \cdot \frac{13}{36} = \frac{49}{72}$, about $68$ percent. So the share $\frac1{\sqrt2}$ was no property of the plane alone. It belongs to the bell curve, which prefers no direction.
:::

:::try polynomialspaces
**Nothing else.** Which subspaces does the derivative keep on the space of all real polynomials? And which does multiplication by $x$ keep?
+++ A hint
For the second: take a polynomial of the smallest degree in $U$, and divide by it with remainder.
+++ Ours
*Derivative.* Besides $0$ and the whole space, it keeps only the spaces of all polynomials of degree at most $k$, for $k \ge 0$. Let $U$ be kept. If $U$ contains a polynomial of degree $k$, it contains its derivatives, which have all degrees from $k$ down to $0$, and so it contains all polynomials of degree at most $k$. If there is a largest degree in $U$, it is one of these spaces or $0$. If not, $U$ contains everything.

*Multiplication.* Let $U \ne 0$ be kept, and let $g \ne 0$ in $U$ have the smallest degree. With $g$ also $xg, x^2g, \dots$ lie in $U$, so all multiples of $g$. If $f$ is in $U$, divide: $f = qg + r$ with $r = 0$ or a smaller degree. $r = f - qg$ lies in $U$, so $r = 0$. Hence $U$ consists of all multiples of $g$. So here there is a kept subspace for each polynomial, up to a factor, and none of finite dimension except $0$.
:::

## Still open

**Which lists of factors are possible?** An operator whose table has no negative entry occurs wherever things are counted or shared out: the balls in the boxes, the fish in the pond. Which $n$ complex numbers can be its factors, if each is counted as often as it is a zero of $\det(t - T)$? The question is from the first half of the twentieth century. For $n \le 4$ [it is solved](https://arxiv.org/abs/1703.10992). For $n = 5$ Brecht Verbeken and Vincent Ginis [announced a criterion](https://arxiv.org/abs/2612.06145v2) on 27 December 2026. For larger $n$ one knows many lists that are possible and many that are not, but no criterion that is as simple and explicit.

:::answer 3
**Which lines and subspaces does an operator keep?** Answer for the last time. Say when a line is certain, what one gains from a larger kept space, and how the kept spaces can lie in one another and beside one another.
:::

:::ours
**Our answer.** A line is kept if the operator only multiplies on it. Whether there is such a line depends on the space and on the numbers. In the real plane a turn can prevent it. In odd real dimension it is certain, over the complex numbers in every finite dimension except $0$, and in infinite dimension it need not exist at all.

But lines are only the smallest case. A kept subspace means that one may look at a part alone, or that one may forget something. If one can find a ladder of kept spaces that grows by one dimension each time, one knows all factors without knowing a single line.

Kept spaces need not have kept partners. Some operators keep only one ladder, others keep $2^n$ subspaces, and the one that multiplies everything by the same number keeps all. Over a finite field there are always as many of dimension $k$ as of dimension $n - k$.

And if one looks at the whole path of a vector instead of the vector, every operator becomes the same one, the push to the left. Then what distinguishes operators is only which space of lists is kept.
:::

:::found
- The sheet that does not change when it is folded, and the sheet to which all others tend
- The chance $\frac1{\sqrt2}$ that a random operator of the plane keeps a line
- A proof by linear algebra that polynomials have complex zeros
- When one may forget a part of a situation
- A ladder of kept spaces, and the fate of the fish
- As many kept subspaces of dimension $k$ as of dimension $n - k$
- One operator that contains all others
:::
