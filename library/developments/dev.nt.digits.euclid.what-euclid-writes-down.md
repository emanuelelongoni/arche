---
id: dev.nt.digits.euclid.what-euclid-writes-down
title: What do the quotients in Euclid's algorithm know?
status: draft
commission: the reading "what-euclid-writes-down" of the inquiry "approximations" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.digits.euclid.what-euclid-writes-down/checks/
mathematics: dev.nt.digits.euclid.what-euclid-writes-down/mathematics.yaml
raised: 2026-12-27
assumes: []
---

Take a sheet of A4 paper. It is $297$ millimetres long and $210$ wide. Cut off a square, as large as possible. What is left is a strip. Cut off squares again, as large as possible, until nothing is left. [Count the squares of each size][^sheet].

[^sheet]: ![sheet]
  The sheet, cut into squares, with their sides in millimetres. Below, the corner at the right is enlarged. There are $1, 2, 2, 2, 2, 2$ squares of the six sizes.

There is $1$ square of the first size, then $2$ of the second, $2$ of the third, and again $2$, and $2$, and $2$. Somebody who hears only the numbers $1, 2, 2, 2, 2, 2$ will soon be able to say: this was a sheet of A4 paper, or something of the same shape.

To cut off squares is [Euclid's algorithm][^euclid] for the two sides. There one wants the last number by which one divides, because it is the greatest common divisor, and the quotients are only a means. Here we look at the quotients.

[^euclid]: [The first page on division](/read/dev.nt.division.linear-equation.reached-from-two): $297 = 1 \cdot 210 + 87$, then $210 = 2 \cdot 87 + 36$, and so on, down to $6 = 2 \cdot 3$. The last square has the side $3 = \gcd(297, 210)$.

:::write guess line
What do the quotients know about the two numbers, and what do they not know? Guess in one line. If you like, try the pairs $1071, 462$ and $51, 22$.
:::

## From the numbers back to the shape

For $1071$ and $462$ the algorithm is

$$\begin{aligned} 1071 &= 2 \cdot 462 + 147, \\ 462 &= 3 \cdot 147 + 21, \\ 147 &= 7 \cdot 21 . \end{aligned}$$

So the numbers are $2, 3, 7$. Go back from the end. The last strip consists of $7$ squares in a row, so its sides have the ratio $7$. The strip before had $3$ squares and then this one. If we divide the second equation by $147$, it says

$$\frac{462}{147} = 3 + \frac{21}{147} = 3 + \frac 17 = \frac{22}7 .$$

And the first one, divided by $462$, says that the whole ratio is $2 + \frac{7}{22} = \frac{51}{22}$. The lengths have gone, and the shape has come back.

:::atom nt.digits.finite | Finite continued fractions
Let $n \ge 0$, let $a_0$ be an integer and let $a_1, \dots, a_n$ be integers that are at least $1$. We write

$$[a_0; a_1, a_2, \dots, a_n] = a_0 + \cfrac{1}{a_1 + \cfrac{1}{a_2 + \cfrac{1}{\ddots + \cfrac 1{a_n}}}}$$

and call the numbers $a_k$ the *digits*. For $n = 0$ this is $[a_0] = a_0$.
:::

So $[a_0; a_1, \dots, a_n] = a_0 + \frac{1}{[a_1; a_2, \dots, a_n]}$ if $n \ge 1$. We have found $\frac{1071}{462} = \frac{51}{22} = [2; 3, 7]$, and the sheet of paper has the shape $\frac{297}{210} = \frac{99}{70} = [1; 2, 2, 2, 2, 2]$.

:::aloud
$[2; 3, 7]$ | the continued fraction two, three, seven
$[a_0; a_1, \dots, a_n]$ | the continued fraction a nought, a one, and so on up to a n
:::

::live nt-digits/own-sheet

:::pause
The next smaller sheet, A5, is half of an A4 sheet, and so it is $210$ by $148$ millimetres, because half a millimetre is left out. Calculate the digits of $\frac{210}{148}$. What do you think has happened?
+++
We get $[1; 2, 2, 1, 1, 2, 2]$. The sheets are meant to have the ratio $\sqrt 2$, which does not change if the longer side is halved. But the sides are rounded to whole millimetres. The first digits do not feel this. The later ones do. For the exact ratio $\sqrt 2$ one can cut for ever, and the digits are $1, 2, 2, 2, \dots$ without end, as a later page will show.
:::

::drills digits

## How many names has a number?

If each square has to be as large as possible, the numbers of squares are always the same, however one cuts a given rectangle. Let us call a list of digits with the value $x$ a *name* of $x$. It seems that a fraction has only one name. Almost.

:::pause
Find another name for $\frac{51}{22} = [2; 3, 7]$. Look at the very end.
+++
We have $7 = 6 + \frac 11$. So $[2; 3, 7] = [2; 3, 6, 1]$. The last of the seven squares [is counted separately][^names].
:::

[^names]: ![names]
  The last strip, counted as $7$, and as $6$ and $1$.

:::atom nt.digits.euclid | Every fraction has two names
Let $a$ and $b \ge 1$ be integers. The quotients in Euclid's algorithm for $a$ and $b$ are the digits of a finite continued fraction for $\frac ab$. If there is more than one digit, the last one is at least $2$.

Every rational number has exactly two finite continued fractions. In the second one the last digit $c$ of the first is replaced by the two digits $c - 1$ and $1$. An irrational number has none.
:::

The first part is what we did with $1071$ and $462$: divide each equation of the algorithm by its divisor, and go back from the end. In the last of several divisions the remainder is $0$, and the number that is divided is larger than the divisor. So the last quotient is at least $2$.

Why are there no others? A single digit $a_0$ is an integer. Now let $x = [a_0; a_1, \dots, a_n]$ with $n \ge 1$, and suppose that the last digit is at least $2$. Then $y = [a_1; a_2, \dots, a_n]$ is larger than $1$, and $x = a_0 + \frac 1y$. So $\frac 1y$ lies strictly between $0$ and $1$. This means that $x$ is not an integer, and that $a_0$ is the largest integer below $x$. So $x$ determines $a_0$. Then $x$ determines $y$ as well, and in the same way $y$ determines $a_1$. So it goes on to the end. If the last digit is $1$ and $n \ge 1$, add it to the digit before. This gives a single digit, or a list with a last digit that is at least $2$, and we have just seen that there is only one such name. And an irrational number has no name, because adding integers and turning fractions upside down gives only fractions.

This answers the question at the beginning. *The quotients know everything about the fraction $\frac ab$, and nothing about the greatest common divisor of $a$ and $b$.* For example, the pairs $51, 22$ and $102, 44$ and $1071, 462$ all have the quotients $2, 3, 7$.

:::recall guess
What did your guess leave out?
:::

::drills names

## Beginning at the front

To calculate $[2; 3, 7]$ we began at the last digit. This is a nuisance if somebody tells us the digits one after the other, and we do not know when they will stop. Can one also begin at the front?

One digit $a$ turns the number $x \ne 0$ into $a + \frac 1x$. If $x$ is written as a fraction $\frac uv$, then

$$a + \frac 1x = a + \frac vu = \frac{au + v}{u} .$$

So the pair $u, v$ becomes the pair $au + v,\ u$. This is what [the matrix][^matrix] $\begin{pmatrix} a & 1 \\ 1 & 0 \end{pmatrix}$ does to the column with the entries $u$ and $v$. Several digits are several matrices, one after the other.

[^matrix]: *A rule to calculate with.* A matrix with two rows times a column is $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \begin{pmatrix} u \\ v \end{pmatrix} = \begin{pmatrix} au + bv \\ cu + dv \end{pmatrix}$. To multiply two matrices, multiply the first one by each column of the second. In a longer product the brackets do not matter, but the order does.

And in a product of matrices the brackets do not matter. Whoever multiplies from the right goes from the last digit to the first. Whoever multiplies from the left begins with the first digit:

$$\begin{pmatrix} 2 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 3 & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 7 & 2 \\ 3 & 1 \end{pmatrix},$$

$$\begin{pmatrix} 7 & 2 \\ 3 & 1 \end{pmatrix} \begin{pmatrix} 7 & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 51 & 7 \\ 22 & 3 \end{pmatrix}.$$

In the first column stands the fraction $\frac{51}{22}$, because the last strip has the ratio $\frac 71$, and the matrix for $7$ has $7$ and $1$ in its first column. In the second stands $\frac 73 = [2; 3]$, the fraction without the last digit. If one more matrix is put at the right end, the first column moves to the second place. The new first column is the new digit times the old first column, plus the old second one.

:::atom nt.digits.matrix | A continued fraction is a product of matrices
Let $a_0$ be an integer, and let $a_1, a_2, \dots$ be integers that are at least $1$. Put $p_{-1} = 1$, $q_{-1} = 0$, $p_0 = a_0$, $q_0 = 1$ and, for $k \ge 1$,

$$p_k = a_k p_{k-1} + p_{k-2}, \qquad q_k = a_k q_{k-1} + q_{k-2} .$$

Then for every $n \ge 0$

$$\begin{pmatrix} a_0 & 1 \\ 1 & 0 \end{pmatrix} \cdots \begin{pmatrix} a_n & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} p_n & p_{n-1} \\ q_n & q_{n-1} \end{pmatrix},$$

and $[a_0; \dots, a_n] = \frac{p_n}{q_n}$. Moreover $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n+1}$.
:::

By hand one writes the digits in a row, and below them two rows of numbers. The first two columns are always $0, 1$ and $1, 0$. (The very first is not in the statement. With it the rule also gives $p_0$ and $q_0$.) After them each new number is the digit above it times the number before, plus the number before that. For the sheet of paper:

| | | | $1$ | $2$ | $2$ | $2$ | $2$ | $2$ |
|---|---|---|---|---|---|---|---|---|
| $p$ | $0$ | $1$ | $1$ | $3$ | $7$ | $17$ | $41$ | $99$ |
| $q$ | $1$ | $0$ | $1$ | $2$ | $5$ | $12$ | $29$ | $70$ |

The equation $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n+1}$ is still to be proved. For $n \ge 1$ put the rule for $p_n$ and $q_n$ into the left side:

$$\begin{aligned} &(a_n p_{n-1} + p_{n-2})\, q_{n-1} - p_{n-1} (a_n q_{n-1} + q_{n-2}) \\ &\quad = -(p_{n-1} q_{n-2} - p_{n-2} q_{n-1}) . \end{aligned}$$

So with each step only the sign changes, and at the beginning $p_0 q_{-1} - p_{-1} q_0 = -1$. Whoever knows determinants sees it at once: each of the $n + 1$ matrices has the determinant $-1$.

A common divisor of $p_n$ and $q_n$ divides the left side, so it divides $1$. The fraction $\frac{p_n}{q_n}$ is always in lowest terms, without any cancelling.

::drills front

## The last but one

What is the equation $p_n q_{n-1} - p_{n-1} q_n = \pm 1$ good for? Look at $\frac{51}{22}$ and at the fraction before it, $\frac 73$. We have $51 \cdot 3 - 22 \cdot 7 = -1$. Multiply by $-21$. As $1071 = 21 \cdot 51$ and $462 = 21 \cdot 22$, this is

$$462 \cdot 7 - 1071 \cdot 3 = 21 .$$

This is the greatest common divisor as a combination of the two numbers. On the first page on division we had to keep two extra columns for it. Now we see what stood in them: [the fractions on the way][^columns].

[^columns]: *The same table.* The two columns of coefficients followed the rule: the line two places above, minus the quotient times the line just above. The rows of $p$ and $q$ follow the same rule with plus. The numbers are the same up to the sign.

:::pause
Somebody insists on the other signs. They want positive integers $x$ and $y$ with $1071 x - 462 y = 21$. How can the second name of $\frac{51}{22}$ help?
+++
The second name $[2; 3, 6, 1]$ has one digit more, so the sign changes. Without its last digit it is $[2; 3, 6] = \frac{44}{19}$. Indeed $51 \cdot 19 - 22 \cdot 44 = 969 - 968 = 1$, and so $1071 \cdot 19 - 462 \cdot 44 = 21$.

So the two names of a fraction are useful: one for each sign.
:::

::live nt-digits/own-sheet show=front

## Backwards

What is the shape for the numbers $7, 3, 2$? Nobody would expect that it has much to do with the shape for $2, 3, 7$.

:::pause
Calculate $[7; 3, 2]$ and compare it with $[2; 3, 7] = \frac{51}{22}$. Try another example, such as $[1; 2, 4]$ and $[4; 2, 1]$.
+++
We get $[7; 3, 2] = 7 + \frac 27 = \frac{51}7$. The numerator is $51$ again! And $[1; 2, 4] = \frac{13}9$, $[4; 2, 1] = \frac{13}3$. [The numerators agree][^back].
:::

[^back]: ![back]
  A rectangle of $51$ by $22$ gives $2$, $3$ and $7$ squares of the three sizes. A rectangle of $51$ by $7$ gives $7$, $3$ and $2$. The labels are the sides of the squares.

This is no accident. *If all digits are at least $1$, then $[a_0; \dots, a_n]$ and $[a_n; \dots, a_0]$ have the same numerator in lowest terms.* There are two reasons, and each of them shows something that the other one hides.

*First reason: a mirror.* Reflect a matrix in the diagonal from the upper left to the lower right, so that rows become columns. The matrices $\begin{pmatrix} a & 1 \\ 1 & 0 \end{pmatrix}$ do not change. In a product [the reflection reverses the order][^reflect] of the factors. So the product for $7, 3, 2$ is the reflected product for $2, 3, 7$:

$$\begin{pmatrix} 51 & 7 \\ 22 & 3 \end{pmatrix} \quad\text{becomes}\quad \begin{pmatrix} 51 & 22 \\ 7 & 3 \end{pmatrix} .$$

[^reflect]: *Try it once.* We have $\begin{pmatrix} a & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} b & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} ab + 1 & a \\ b & 1 \end{pmatrix}$. If $a$ and $b$ are exchanged, the two entries $a$ and $b$ change places, and this is the reflection. For any two matrices it follows in the same way from the rule for the product.

The corner $51$ stays in its place. This reason also tells the new denominator. It is $p_{n-1}$, the numerator of the last fraction but one.

*Second reason: a count.* For three digits $a, b, c$ the numerator is $abc + a + c$. The same number belongs to a strip of three cells. Cover it with [squares and dominoes][^strip]. A square on the first cell can have one of $a$ colours, on the second one of $b$, on the third one of $c$. A domino covers two neighbouring cells and has only one colour. There are $abc$ ways with squares alone, $c$ ways with the domino at the left, and $a$ ways with the domino at the right.

[^strip]: ![strip]
  The three patterns of squares and dominoes on three cells. On a square stands the number of its possible colours, and at the right the number of ways to colour the pattern.

:::pause
Let all digits be at least $1$. Why is $p_n$, for any number of digits, the number of ways to cover a strip of $n + 1$ cells, if the cells have the numbers $0, 1, \dots, n$ and a square on the cell $k$ can have $a_k$ colours? Look at the right end.
+++
At the right end lies a square or a domino. If it is a square, there are $a_n$ colours for it, and $p_{n-1}$ ways to cover the rest. If it is a domino, there are $p_{n-2}$ ways to cover the rest. So the number of ways follows the rule $p_n = a_n p_{n-1} + p_{n-2}$. For one cell it is $a_0 = p_0$, and for no cell it is $1 = p_{-1}$.
:::

And now the claim about the numerators is clear without any calculation: *turn the strip round.*

:::note
*What each reason sees.* The mirror needs matrices, but it gives all four numbers. The equation between the matrices also holds if some digits are negative, though then a list may have no value when it is read backwards. The count needs digits that are not negative. In return it says what the number $51$ counts, and it proves an equality [by matching](/read/dev.comb.tally.rules.same-number), without any formula.
:::

::drills backwards

::live nt-digits/own-sheet show=back

:::write whole-proof proof | The last fraction but one, with nothing in front of you
Let $a_0$ be an integer and $a_1, \dots, a_n$ integers that are at least $1$, with $n \ge 1$. Define $p_k$ and $q_k$ by $p_{-1} = 1$, $q_{-1} = 0$, $p_0 = a_0$, $q_0 = 1$ and the rules $p_k = a_k p_{k-1} + p_{k-2}$ and $q_k = a_k q_{k-1} + q_{k-2}$ for $1 \le k \le n$. Show that $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n+1}$. Conclude that $p_n$ and $q_n$ are coprime, and find integers $x$ and $y$ with $p_n x + q_n y = 1$.
+++ hint
Call the left side $D_n$, and express $D_n$ by $D_{n-1}$.
+++
Put $D_k = p_k q_{k-1} - p_{k-1} q_k$ for $k \ge 0$. Then $D_0 = a_0 \cdot 0 - 1 \cdot 1 = -1$. For $k \ge 1$ the rules give
$$\begin{aligned} D_k &= (a_k p_{k-1} + p_{k-2})\, q_{k-1} - p_{k-1}(a_k q_{k-1} + q_{k-2}) \\ &= p_{k-2} q_{k-1} - p_{k-1} q_{k-2} = -D_{k-1} . \end{aligned}$$
So $D_n = (-1)^n D_0 = (-1)^{n+1}$.

A common divisor of $p_n$ and $q_n$ divides $D_n$, which is $1$ or $-1$. So they are coprime. Multiply the equation by $D_n$. As $D_n^2 = 1$, we get $p_n x + q_n y = 1$ with $x = D_n q_{n-1}$ and $y = -D_n p_{n-1}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What a calculation throws away may be worth keeping. The last divisor is the greatest common divisor, and the quotients know the shape.
- If one step of a calculation is a matrix, the whole can be done from either end.
- If there are at least two digits, the fraction without the last one solves a linear equation, up to the sign.
- If a formula is symmetric and one does not see why, look for something that it counts.
:::

## Problems

:::write mirror proof | A mirror in the middle
The digits of $[2; 1, 1, 2] = \frac{13}5$ read the same from both ends, and there are four of them. Two things can be seen: $13$ divides $5^2 + 1$, and $13 = 3^2 + 2^2$. Let $a_0, \dots, a_n$ be integers that are at least $1$ and read the same from both ends, and let their number $n + 1$ be even. Let $\frac pq = [a_0; \dots, a_n]$ in lowest terms, with $q > 0$. Show that $p$ divides $q^2 + 1$, and that $p$ is a sum of two squares of positive integers.
+++ hint
For the first claim: what is $p_{n-1}$ if the digits read the same backwards?
+++ hint
For the second claim: cover a strip by squares and dominoes, and look at the line in the middle.
+++
*First claim.* Reflecting the product of the matrices reverses the digits. Here this changes nothing, so the product is symmetric, and $p_{n-1} = q_n = q$. As $n + 1$ is even, $p_n q_{n-1} - p_{n-1} q_n = 1$. So $p\, q_{n-1} = q^2 + 1$.

*Second claim.* Let $n + 1 = 2h$. The number $p$ counts the ways to cover a strip of $2h$ cells. Either the line in the middle is not covered by a domino. Then each half is covered for itself. The right half is the mirror image of the left one, so both can be covered in equally many ways, say in $r$ ways, and this gives $r^2$. Or a domino lies across the middle. Then $h - 1$ cells are left on each side, and again both sides can be covered in equally many ways, say $s$. This gives $s^2$. So $p = r^2 + s^2$, and $r$ and $s$ are at least $1$.

For $[2; 1, 1, 2]$ we have $r = 2 \cdot 1 + 1 = 3$ and $s = 2$.
:::

:::write slowest proof | The smallest rectangle with squares of many sizes
Let $a > b \ge 1$ be integers, and let Euclid's algorithm for them need $N \ge 1$ divisions. Show that $b \ge F_{N+1}$ and $a \ge F_{N+2}$, where $F_1 = F_2 = 1$ and $F_{k+2} = F_{k+1} + F_k$ are the Fibonacci numbers. Show that the numbers $a = F_{N+2}$ and $b = F_{N+1}$ do need $N$ divisions.
+++ hint
Which digits make $p_n$ and $q_n$ as small as possible? Remember that the last one is at least $2$.
+++
Let $\frac ab = [c_1; c_2, \dots, c_N]$ with the quotients as digits. As $a > b$, all of them are at least $1$, and the last one is at least $2$. (If $N = 1$, the only digit is $\frac ab \ge 2$.)

The algorithm goes backwards from the last divisor $r_N = d \ge 1$. We have $r_{N-1} = c_N d \ge 2d$, and $r_{i-1} = c_i r_i + r_{i+1} \ge r_i + r_{i+1}$ for $i < N$, where $r_0 = a$ and $r_1 = b$. So $r_N \ge 1 = F_2$ and $r_{N-1} \ge 2 = F_3$, and step by step $r_{N-j} \ge F_{j+2}$. For $j = N - 1$ and $j = N$ this gives $b \ge F_{N+1}$ and $a \ge F_{N+2}$.

For $a = F_{N+2}$ and $b = F_{N+1}$ the algorithm needs $N$ divisions, because $F_{k+2} = 1 \cdot F_{k+1} + F_k$ is a division with remainder for $k \ge 2$, and the last one is $F_3 = 2 \cdot F_2$. So consecutive Fibonacci numbers are the smallest pair for each number of divisions.
:::
