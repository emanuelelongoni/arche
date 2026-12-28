---
id: dev.mod.grid.constants.no-constant-left
title: How many constants does a linear system of differential equations leave free?
status: draft
commission: the reading "how-many-free-constants" of the inquiry "pid-modules" in docs/proposals/levels/designs/pid-modules.yaml
mathematics: dev.mod.grid.constants.no-constant-left/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Look for two smooth functions $x$ and $y$ of the time with

$$\begin{aligned} x'' + x + y'' &= 0 , \\ x'' + y'' - y &= 0 . \end{aligned}$$

One equation of second order, such as $x'' = -x$, leaves two constants free, for example the place and the speed at the time $0$. Here are two equations of second order.

:::write guess line
How many constants are free here?
:::

Subtract the second equation from the first:

$$x + y = 0 .$$

So $x'' + y'' = 0$ as well, and then the first equation says $x = 0$, and the second $y = 0$. There is no solution but this one. None of the four constants is left.

Now take two other equations of second order, $x'' = y$ and $y'' = x$. Put the first into the second and get $x'''' = x$. This leaves four constants free, and then $y$ is known. Here all four are there. How can one see beforehand how many there will be?

## Differentiation as a number

Write $D$ for differentiation. Then $x'' + x = (D^2 + 1)x$, and the system becomes

$$\begin{pmatrix} D^2 + 1 & D^2 \\ D^2 & D^2 - 1 \end{pmatrix} \begin{pmatrix} x \\ y \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix} .$$

This is a system of linear equations whose coefficients are polynomials in $D$. Polynomials in $D$ can be added and multiplied like polynomials in a letter $t$, because $D$ commutes with itself and with constants. [*So the polynomials are the scalars, and the functions are the vectors.*](/read/dev.lin.annihilate.module.times-t) One is used to the opposite: usually functions are what one calculates with. Here a function is something on which a polynomial acts.

What can we do with such a system? We may add a polynomial multiple of one equation to another one, and we may replace the unknowns by others, as long as every step can be undone. This is [what brings a matrix over a principal ideal domain to a diagonal](/read/dev.mod.grid.diagonal.six-ten-fifteen), and $K[t]$ is one for every field $K$. So let $A$ be the matrix of the system, and let $P$ and $Q$ be invertible matrices of polynomials such that $PAQ$ is diagonal. Write the column of the unknowns as $Qz$. Then the system falls apart into equations with one unknown each,

$$a_1(D)\,z_1 = 0 , \quad a_2(D)\,z_2 = 0 , \quad \dots$$

:::pause
Bring the matrix of the opening to its diagonal. What does the determinant say?
+++
Subtract the second row from the first, which gives $(1, 1)$, and then $D^2$ times this from the second, which gives $(0, -1)$. Clear the $1$ above. Up to a sign this is the identity matrix, so the equations say $x = 0$ and $y = 0$. The determinant is
$$(D^2 + 1)(D^2 - 1) - D^4 = -1 .$$
:::

Where are the four constants? The terms with $D^4$ have cancelled. For $x'' = y$, $y'' = x$ the determinant is $D^4 - 1$, and nothing has cancelled. This suggests that the *degree of the determinant* is what counts.

## One equation, one unknown

For this we must know one thing: how many solutions has a single equation $p(D)z = 0$? Everything about functions is in this question, and all the rest is about matrices.

It is easier to begin with sequences $(x_0, x_1, x_2, \dots)$ in place of functions, with numbers from any field $K$. In the place of the derivative stands the shift $S$, which forgets the first number and moves the others:

$$S(x_0, x_1, x_2, \dots) = (x_1, x_2, x_3, \dots) .$$

[An equation $p(S)x = f$ is a recurrence.](/read/dev.lin.annihilate.cyclic.move-the-list) For example $(S^2 - S - 1)x = 0$ says that $x_{j+2} = x_{j+1} + x_j$ for all $j$.

:::pause
Let $p$ have the degree $d$, and let $f$ be any sequence. How many solutions has $p(S)x = f$?
+++
The equation says for each $j$ how $x_{j+d}$ is calculated from the $d$ numbers before it and from $f_j$, because the highest coefficient of $p$ is not $0$. So $x_0, \dots, x_{d-1}$ can be chosen freely, and then everything is determined. There are solutions for every $f$, and for $f = 0$ they form a space of dimension $d$.
:::

Now functions $\mathbb{R} \to \mathbb{C}$ that can be differentiated as often as one likes. Over the complex numbers [every polynomial splits](/atom/ana.complex.fundamental-algebra) into linear factors, so it is enough to understand $D - \lambda$. The function

$$y(s) = e^{\lambda s} \int_0^s e^{-\lambda r} f(r)\,dr$$

satisfies $y' - \lambda y = f$. And if $y' = \lambda y$, then the derivative of $e^{-\lambda s}y$ is $0$, so [$y$ is a multiple of $e^{\lambda s}$](/read/dev.ana.ode.exponential.ball-on-the-ice). So $D - \lambda$ [reaches every function and forgets one constant][^boxes]. A product of $d$ such factors reaches every function too, and it forgets $d$ constants: for each factor one integrates once.

[^boxes]: ![boxes]
  On the left the scalars. No polynomial of positive degree has an inverse there. On the right the functions. $D - \lambda$ reaches all of them and forgets one constant.

:::atom mod.grid.sequences-functions | Each polynomial can be undone, and forgets its degree
(a) Let $K$ be a field, and let $F$ be the space of all sequences in $K$, on which $t$ acts as the shift.

(b) Let $K = \mathbb{C}$, and let $F$ be the space of all functions $\mathbb{R} \to \mathbb{C}$ that can be differentiated as often as one likes, on which $t$ acts as differentiation.

In both cases for every $p \ne 0$ in $K[t]$ the equation $py = f$ has a solution $y$ in $F$ for each $f$ in $F$, and the solutions of $py = 0$ form a space of dimension $\deg p$.
:::

One says that $F$ is *divisible*: one can divide by each $p \ne 0$. But one should not write $\frac1p\,y$, since the result is not unique. And the polynomials themselves cannot be divided. *What the scalars lack, the unknowns have.*

## Count along the diagonal

Now let $A$ be an $n \times n$ matrix of polynomials with $\det A \ne 0$, and $PAQ$ its diagonal form with the entries $a_1, \dots, a_n$. As $Q$ can be undone, the solutions of $Ay = 0$ correspond to those of the diagonal system. There $z_i$ has $\deg a_i$ free constants. The product $a_1 \cdots a_n$ is the determinant of $A$ up to a constant factor, because $\det P$ and $\det Q$ are units, that is, constants other than $0$. And degrees add.

:::atom mod.grid.constants | The degree of the determinant
Let $K$ be a field and $F$ a module over $K[t]$ in which for every $p \ne 0$ the solutions of $py = 0$ form a space of dimension $\deg p$. Let $A$ be an $m \times n$ matrix over $K[t]$ with $m, n \ge 1$.

(a) Let $m \ge n$, let some $n \times n$ minor of $A$ be different from $0$, and let $g$ be the greatest common divisor of these minors. The solutions $y$ in $F^n$ of $Ay = 0$ form a space of dimension $\deg g$. For $m = n$ this is $\deg \det A$.

(b) If $m < n$ or all $n \times n$ minors are $0$, then this space has infinite dimension.
:::

In (b) some unknown $z_i$ does not appear in the diagonal system at all, or only with the coefficient $0$. So a whole function is free, and not only a constant.

Take two equations with polynomials of your choice, and count.

::live mod-grid/constants

::drills count

## When the orders add up

Two equations of second order gave four constants in one case and none in the other. Usually one adds the orders. When is this right?

Let $r_i$ be the order of the $i$-th equation, so that the degrees in the $i$-th row are at most $r_i$. A product in the determinant takes one entry from each row. Its degree is at most $r_1 + \dots + r_n$, and the term with this degree comes only from the highest terms in all rows. So write down for each row only the numbers in front of $D^{r_i}$. This gives a matrix $L$ of numbers.

:::pause
Write down $L$ for the two examples, $x'' + x + y'' = 0$, $x'' + y'' - y = 0$ and $x'' - y = 0$, $y'' - x = 0$.
+++
$$\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \qquad\text{and}\qquad \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} .$$
The first has the determinant $0$, the second $1$.
:::

:::atom mod.grid.highest-terms | The highest coefficients
Let $K$ be a field, $A$ an $n \times n$ matrix over $K[t]$ with $n \ge 1$, and $r_1, \dots, r_n \ge 0$ integers such that all entries of row $i$ have a degree of at most $r_i$. Let $L$ be the matrix of the coefficients at $t^{r_i}$ in the rows $i$.

(a) $\det A$ has no term of a degree above $r_1 + \dots + r_n$, and its coefficient at this degree is $\det L$.

(b) Let $\det A \ne 0$, and let $F$ be as before. The solutions $y$ in $F^n$ of $Ay = 0$ form a space of dimension at most $r_1 + \dots + r_n$. There is equality if and only if $\det L \ne 0$.
:::

So the sum of the orders is right exactly if the highest terms of the equations are independent. In the opening they were the same, $x'' + y''$, and the two equations together contained one of order $0$. But $L$ says only *that* constants are lost. How many are left the whole determinant decides.

## With a right side

Now let functions $f$ and $g$ stand on the right. In the opening subtraction gives $x + y = f - g$, so $x'' + y'' = f'' - g''$, and

$$x = f - f'' + g'' , \qquad y = f'' - g'' - g .$$

These functions do satisfy both equations. So for each $f$ and $g$ there is exactly one solution, and we have not integrated once.

But if there are more equations than unknowns, something may go wrong.

:::pause
When is there a function $x$ with $x'' - x = f$ and $x' - x = g$? Look for a combination of the equations and of their derivatives in which $x$ disappears.
+++
$x'' - x = (D + 1)(D - 1)x$. So the first equation minus the second minus the derivative of the second gives $0 = f - g - g'$. The condition is $f = g' + g$. If it holds, solve the second equation, and the first follows.
:::

[In whole numbers](/read/dev.mod.grid.solve.a-hidden-half) an obstacle could hide in a combination with fractions, because the right sides could not be divided. Here they can. So we expect that the only obstacle is again the old one, $0 = 1$, or rather that $0$ equals something that is not $0$.

:::atom mod.grid.divisible | Only combinations that give zero
Let $R$ be a principal ideal domain and $F$ an $R$-module in which $ay = f$ has a solution for all $a \ne 0$ in $R$ and all $f$ in $F$. Let $A$ be an $m \times n$ matrix over $R$ and $f$ in $F^m$. There is a $y$ in $F^n$ with $Ay = f$ if and only if $uf = 0$ for every row $u$ in $R^m$ with $uA = 0$.
:::

:::pause
Prove it with the diagonal form $\Delta = PAQ$. Which rows $u$ does one need?
+++
If $Ay = f$ and $uA = 0$, then $uf = uAy = 0$. Conversely put $y = Qz$ and $h = Pf$. The system becomes $\Delta z = h$. An equation $a_iz_i = h_i$ with $a_i \ne 0$ has a solution, since we can divide in $F$. If the $i$-th row of $\Delta$ is $0$, let $u$ be the $i$-th row of $P$. Then $uAQ = 0$, so $uA = 0$, and by assumption $h_i = uf = 0$. So this equation says $0 = 0$. Put all other $z_i$ equal to $0$.
:::

It is the same proof as for whole numbers, line by line. There a row was needed for each number that could not be divided out. *The more one can divide among the unknowns, the fewer obstacles there are.*

::drills right-sides

:::recall guess
None. The two highest terms are equal and cancel. The determinant $-1$ has the degree $0$.
:::

:::note
*Real functions.* If the polynomials have real coefficients, the same numbers count the real solutions. The real and the imaginary part of a complex solution are solutions, so a basis of the real solutions over $\mathbb{R}$ is a basis of the complex ones over $\mathbb{C}$.
:::

:::write whole-proof proof | The degree counts
Let $A$ be an $n \times n$ matrix over $K[t]$, $n \ge 1$, with $\det A \ne 0$, and let $F$ be a $K[t]$-module in which for each $p \ne 0$ the solutions of $py = 0$ form a space of dimension $\deg p$. You may use that $PAQ$ is diagonal for some invertible matrices $P$ and $Q$ over $K[t]$. Prove without looking back that the solutions $y$ in $F^n$ of $Ay = 0$ form a space of dimension $\deg \det A$.
+++
Let $a_1, \dots, a_n$ be the diagonal of $\Delta = PAQ$. For $z$ in $F^n$ put $y = Qz$. As $Q$ is invertible, this is a linear bijection of $F^n$. We have $Ay = 0$ exactly if $PAQz = 0$, since $P$ is invertible, that is, if $a_iz_i = 0$ for all $i$. As $\det \Delta = \det P \cdot \det A \cdot \det Q$ and $\det P$, $\det Q$ are constants other than $0$, no $a_i$ is $0$. So the $z$ form a space of dimension $\deg a_1 + \dots + \deg a_n = \deg(a_1 \cdots a_n) = \deg \det A$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Write differentiation as a letter. Then a system with constant coefficients is a matrix of polynomials, and functions are the vectors on which they act.
- For as many equations as unknowns, the free constants are as many as the degree of the determinant, if it is not $0$. If it is $0$, whole functions are free.
- The sum of the orders is right exactly if the matrix of the highest coefficients is invertible.
- All analysis is in one equation with one unknown. The diagonal form does the rest.
- If one can divide among the unknowns, a right side is impossible only if a combination of the equations gives $0$ on the left and not on the right.
:::

## Problems

:::write one-sign proof | One sign is changed
(a) How many constants are free in the solutions of $x'' + x + y'' = 0$, $x'' + y'' + y = 0$?

(b) Find all real solutions.
+++ hint
(b) Subtract the equations.
+++
(a) The determinant is $(D^2 + 1)^2 - D^4 = 2D^2 + 1$. Its degree is $2$, so two constants are free, over the real numbers as well.

(b) The difference of the equations is $x - y = 0$. So $y = x$ and $2x'' + x = 0$. The solutions are $x = y = \alpha \cos \frac s{\sqrt2} + \beta \sin \frac s{\sqrt2}$ with real $\alpha$ and $\beta$.
:::

:::write pairs-of-sequences proof | Pairs of sequences
Look for pairs of sequences in a field $K$.

(a) Let $K$ be the field with two elements. How many pairs satisfy $x_{j+2} = x_{j+1} + y_j$ and $y_{j+2} = x_j + y_{j+1}$ for all $j \ge 0$?

(b) What is the dimension of the space of all pairs with $x_{j+1} + y_{j+1} = x_j$ and $x_{j+1} + y_{j+1} = y_j$ for all $j \ge 0$, over the rational numbers and over the field with two elements?
+++ hint
Write down the matrix with polynomials in the shift.
+++
(a) The matrix is $\begin{pmatrix} S^2 - S & -1 \\ -1 & S^2 - S \end{pmatrix}$, and the matrix of the highest coefficients is the identity. So the orders add up to $4$, and there are $2^4 = 16$ pairs. One may choose $x_0, x_1, y_0, y_1$.

(b) The matrix is $\begin{pmatrix} S - 1 & S \\ S & S - 1 \end{pmatrix}$ with the determinant $(S - 1)^2 - S^2 = 1 - 2S$. Over the rational numbers its degree is $1$. The solutions are $x_j = y_j$ with $2x_{j+1} = x_j$. Over the field with two elements the determinant is $1$, and only the pair of zero sequences is left.
:::

:::write where-can-one-divide proof | Where can one divide?
A module $F$ over a principal ideal domain $R$ is divisible if $ay = f$ has a solution $y$ for all $a \ne 0$ in $R$ and all $f$ in $F$. Which of these are divisible?

(a) The group $\mathbb{Q}/\mathbb{Z}$ over $\mathbb{Z}$.

(b) The smooth functions $x$ from $\mathbb{R}$ to $\mathbb{C}$ with $x(s + 1) = x(s)$ for all $s$, over $\mathbb{C}[D]$.

(c) A space $V \ne 0$ of finite dimension with an operator $T$, over $K[t]$.
+++
(a) Yes. For $a \ne 0$ the class of $\frac bc$ is $a$ times the class of $\frac b{ac}$.

(b) No. The equation $x' = 1$ has only the solutions $s + c$, and they do not repeat.

(c) No. By the theorem of Cayley and Hamilton the characteristic polynomial $p$ of $T$ satisfies $p(T) = 0$, and $p \ne 0$. For $f \ne 0$ the equation $py = f$ has no solution.
:::
