title: Nothing found
question: When may you stop looking for a solution?
design: diophantine
needs: remainders; prime factors; square roots that are not fractions; calculating with a + b√d; for the seventh part, what a program is
colour: #8c4a00
form: chapters

# Nothing found
@ What does a long search prove?

Take a whole number $y$, square it, multiply by $991$ and add $1$. Is the result a square? For $y = 1$ you get $992$, and $31^2 = 961$, $32^2 = 1024$. For $y = 2$ you get $3965$, and $63^2 = 3969$. No again. We are looking for positive whole numbers with
$$x^2 - 991\,y^2 = 1 .$$

A machine can go on where the hand gets tired. Here it searches for you, each time ten times as far. There are other equations beside this one.

:::piece far
:::

*Choose an equation and go on until something comes, or until you have had enough.*

A fast computer tests, say, a thousand million numbers $y$ in a second. In the time since the beginning of the universe, about $4 \cdot 10^{17}$ seconds, it would have reached a number with $27$ digits, and it would have found nothing for $991$. Few people would go on. But the smallest solution is
$$y = 12\,055\,735\,790\,331\,359\,447\,442\,538\,767 .$$
It has $29$ digits. Whoever stops before that and says "there is none" is wrong.

For the equation $x^2 + y^2 = 3z^2$ the machine does not find anything either. Is there a solution with thirty digits? With a million?

:::try three
Show that there is none, except $x = y = z = 0$.
+++ A hint
Which remainders can a square leave on division by $3$? What does this say about $x$ and $y$ if $x^2 + y^2$ is divisible by $3$?
+++ Another hint
You may first divide $x$, $y$ and $z$ by all factors that they have in common.
+++ Ours
Suppose that there is a solution other than zero. Divide the three numbers by their greatest common divisor. What remains is a solution without a common factor.

A square leaves $0$ or $1$ on division by $3$. The sum $x^2 + y^2$ is divisible by $3$, and with $0$ and $1$ this happens only as $0 + 0$. So $3$ divides $x$ and $y$, and $9$ divides $x^2 + y^2 = 3z^2$. Then $3$ divides $z^2$, and so it divides $z$. Now all three have the factor $3$, and they were to have none.
:::

The two equations look alike, and the machine says the same about both: nothing found. For one of them this will be true for ever, and three remainders prove it. For the other it will turn out to be false.

:::answer 0
You have searched for a solution for a long time, and nothing has come. **When may you stop?** Say what you think now.
:::

## Remainders

The proof did not look at large numbers at all. It put all whole numbers into three boxes, and in no combination of boxes was there room for a solution. Such a proof can be found by trying. Choose a divisor $m$. Then $x$ and $y$ have only $m$ remainders each, and one can test all pairs.

:::piece clock
:::

A dark field says: with these remainders the two sides of the equation agree, if one only looks at the remainder on division by $m$. If no field is dark, the equation has no solution, not even one with a million digits.

:::try moduli
Which of the equations can you finish off in this way? Which divisor did it?
+++ Ours
For $x^2 - 5y^2 = 2$ the divisor $5$ is enough. A square leaves $0$, $1$ or $4$, and never $2$. The divisor $4$ does it too, because a difference of $x^2$ and $5y^2$ leaves $0$, $1$ or $3$ on division by $4$.

For $x^3 - 7y^3 = 3$ take the divisor $7$. Cubes leave $0$, $1$ or $6$, and never $3$.

The other two never give an empty board. For $x^2 - 2y^2 = 7$ no divisor can do it, since $3^2 - 2 \cdot 1^2 = 7$, and the remainders of $3$ and $1$ are always there. For $y^2 = x^3 + 7$ you will not find a divisor either, and you will not find a solution.
:::

:::try seven
No number that leaves $7$ on division by $8$ is a sum of three squares. Prove it.
+++ Ours
An odd square is $(2k+1)^2 = 4k(k+1) + 1$, and $k(k+1)$ is even. So it leaves $1$ on division by $8$. An even square leaves $0$ or $4$. To get $7$, or any odd number, with three of them, one or three must be odd. Three odd ones give $3$. One odd one gives $1$ plus $0$, $4$ or $8$, so it leaves $1$ or $5$. Never $7$.
:::

## Between two neighbours

Here is another way to finish with infinitely many numbers at once. We ask when
$$1 + x + x^2 + x^3 + x^4$$
is a square. For $x = 3$ it is $1 + 3 + 9 + 27 + 81 = 121 = 11^2$. For $x = 4$ it is $341$, for $x = 5$ it is $781$, for $x = 6$ it is $1555$. None of these three is a square. Remainders cannot help, because there is a solution.

:::try squeeze
Multiply by $4$, and compare the number with the squares of $2x^2 + x$ and $2x^2 + x + 1$. Which whole numbers $x$, positive or negative, make the sum a square?
+++ A hint
If $N$ is a square, so is $4N$. Subtract $(2x^2+x)^2 = 4x^4 + 4x^3 + x^2$ from $4N$.
+++ Another hint
For which $x$ is $4N$ smaller than the second square? The difference can be factored.
+++ Ours
Let $N$ be the sum. Then $4N - (2x^2+x)^2 = 3x^2 + 4x + 4 = 2x^2 + (x+2)^2$, and this is positive for every $x$. On the other side $(2x^2+x+1)^2 - 4N = x^2 - 2x - 3 = (x-3)(x+1)$. This is positive for $x > 3$ and for $x < -1$.

For whole $x$ the number $2x^2 + x = x(2x+1)$ is not negative. So for $x > 3$ and for $x < -1$ the number $4N$ lies strictly between the squares of two neighbouring numbers, and it is no square. Only $x = -1, 0, 1, 2, 3$ remain, with the sums $1, 1, 5, 31, 121$. So the answer is $-1$, $0$ and $3$.
:::

For $x = 5$ one sees it happen: $55^2 = 3025$, then $4 \cdot 781 = 3124$, then $56^2 = 3136$. Between two neighbouring squares there is no room for a third, and from $x = 4$ on the number is locked in for ever.

Why does it work? The root of a polynomial that begins with $x^4$ is close to a polynomial that begins with $x^2$. For $1 + x + x^2 + x^3$ the root grows like $x^{3/2}$, and there are no two neighbours ready that would go with it. And indeed $1 + 7 + 49 + 343 = 400 = 20^2$.

Two ways to stop have come up so far. In the first, the infinitely many numbers fall into a few boxes. In the second, all large numbers are excluded, and one looks at the rest. Neither could be read off from the search.

# One line for each
@ How do you list infinitely many without missing one?

A clay tablet from Babylonia, almost four thousand years old, has the numbers $12709$ and $18541$ in one row. They belong to a right triangle: $18541^2 - 12709^2 = 13500^2$. The tablet is known as Plimpton 322. The third number is not on what is left of it, and how its writer found the rows is disputed. Nobody finds such a triangle by trying.

This time there are plenty of solutions, and the question is the other way round. You have found many. When may you say that you have them *all*?

We look for positive whole numbers with $a^2 + b^2 = c^2$. Divide by $c^2$. Then $x = \frac ac$ and $y = \frac bc$ are fractions with $x^2 + y^2 = 1$. So the question is where the circle with radius $1$ passes through points with two fractions as coordinates. One such point costs nothing: $(-1, 0)$.

:::piece ray
:::

*Turn the line with the two numbers. Can you find the triangle with the sides $20$, $21$, $29$?*

:::try second
Draw the line with the slope $t$ through $(-1, 0)$, so $y = t(x+1)$. Where does it meet the circle again?
+++ A hint
Put $y = t(x+1)$ into $x^2 + y^2 = 1$, and use $1 - x^2 = (1-x)(1+x)$.
+++ Ours
We get $t^2(x+1)^2 = (1-x)(1+x)$. At the other point $x + 1$ is not $0$, so $t^2(x+1) = 1 - x$. This gives
$$x = \frac{1 - t^2}{1 + t^2}, \quad y = \frac{2t}{1 + t^2} .$$
:::

So if $t$ is a fraction, both coordinates are fractions. And if both coordinates are fractions, then $t = \frac y{x+1}$ is a fraction. *No point can escape.* Each has exactly one line, each fraction gives exactly one line, and the fractions we know how to list.

:::try all
Write $t = \frac nm$ with positive whole numbers $n < m$ without a common factor. This gives the triangle with the sides
$$m^2 - n^2, \quad 2mn, \quad m^2 + n^2 .$$
Which $t$ belongs to the triangle $3, 4, 5$? Which belongs to $4, 3, 5$? One of the two gives you $8, 6, 10$. Why?
+++ A hint
$t = \frac b{a + c}$. When can the three sides have a common factor?
+++ Ours
For $a = 3$, $b = 4$ we get $t = \frac48 = \frac12$, and $m = 2$, $n = 1$ gives $3, 4, 5$. For $a = 4$, $b = 3$ we get $t = \frac39 = \frac13$, and $m = 3$, $n = 1$ gives $8, 6, 10$.

If $m$ and $n$ are both odd, all three sides are even. If they are not both odd, then $m^2 + n^2$ is odd. A prime that divides it and one of the other sides is then odd. If it divides $2mn$, it divides $m$ or $n$, and with $m^2 + n^2$ the other one as well. If it divides $m^2 - n^2$, it divides the sum $2m^2$ and the difference $2n^2$, and again both. But $m$ and $n$ have no common factor. So the sides have none.
:::

:::law All right triangles
Let $m > n$ be positive whole numbers without a common factor and not both odd. Then $m^2 - n^2$, $2mn$, $m^2 + n^2$ are the sides of a right triangle, and they have no common factor. Every right triangle whose sides are whole numbers without a common factor arises in this way, from exactly one pair, if one takes the even one of the two short sides for $2mn$.
:::

*Proof.* Let $a, b, c$ be the sides of such a triangle. If $a$ and $b$ were both even, all three would be. If both were odd, $c^2$ would leave $2$ on division by $4$, and no square does. So exactly one is even, say $b$. Let $\frac b{a+c} = \frac nm$ without a common factor. This is smaller than $1$, since $b < c$. We know that $\frac ac = \frac{m^2-n^2}{m^2+n^2}$ and $\frac bc = \frac{2mn}{m^2+n^2}$.

Suppose that $m$ and $n$ were both odd. Then half the sum $p$ and half the difference $q$ of the two are whole numbers without a common factor, and not both odd, since $p + q = m$. A calculation gives $m^2 - n^2 = 4pq$ and $m^2 + n^2 = 2(p^2 + q^2)$, so $\frac ac = \frac{2pq}{p^2 + q^2}$. As we have seen, nothing can be cancelled in this fraction. Nothing can be cancelled in $\frac ac$ either, because a common prime of $a$ and $c$ would divide $b$. So $a = 2pq$ is even. But $b$ was the even one.

So $m$ and $n$ are not both odd, nothing can be cancelled in the two fractions, and $a$, $b$, $c$ are the three numbers of the theorem. The pair is unique, because $\frac nm$ is. $\square$

For the row of the tablet $\frac{13500}{12709 + 18541} = \frac{13500}{31250} = \frac{54}{125}$. So $m = 125$ and $n = 54$.

## Other curves

What was needed? An equation of degree two, and one point to stand on.

:::try sixty
In a triangle with an angle of $120°$ the sides satisfy $a^2 + ab + b^2 = c^2$, if $c$ lies opposite that angle. Find one with whole sides, and then a formula for all points with fractions on the curve $x^2 + xy + y^2 = 1$.
+++ A hint
The point $(-1, 0)$ lies on this curve too.
+++ Ours
Put $y = t(x+1)$. Then $x^2 - 1 + xt(x+1) + t^2(x+1)^2 = 0$, and for $x \neq -1$ we may divide by $x + 1$. This leaves $x - 1 + tx + t^2(x+1) = 0$, so
$$x = \frac{1 - t^2}{1 + t + t^2}, \quad y = \frac{2t + t^2}{1 + t + t^2} .$$
For $t = \frac12$ this is $\left(\frac37, \frac57\right)$. And $9 + 15 + 25 = 49$. The triangle has the sides $3$, $5$ and $7$. There is one line through $(-1,0)$ that has no slope, the vertical one. It meets the curve again in $(-1, 1)$, and one has to add this point.
:::

The formulas for the circle are useful to people who never look for whole numbers. Every point of the circle is $(\cos\varphi, \sin\varphi)$, and the slope $t$ is then $\tan\frac\varphi2$, because the angle at $(-1,0)$ is half the angle at the centre. So cosine and sine are fractions made of $t$. An integral over sines and cosines, however they are added, multiplied and divided, becomes an integral over a fraction made of polynomials, and those can be solved. The line does both.

Without a point to stand on, the lines are no use. On the circle $x^2 + y^2 = 3$ there is no point with two fractions at all. With a common denominator $z$ it would solve $x^2 + y^2 = 3z^2$.

And with degree three? A line meets the curve $y^2 = x^3 - 2$ in up to three points. If you know one, two remain, and their coordinates may contain a root. If you know two, the third is a fraction for certain. And if you know only one, you can draw the tangent there, which counts for two.

:::try tangent
The point $(3, 5)$ lies on $y^2 = x^3 - 2$. The tangent there has the slope $\frac{27}{10}$. Where does it meet the curve again?
+++ A hint
If $x^3 - s^2x^2 + \dots$ has the zeros $3$, $3$ and $x_1$, what is their sum?
+++ Ours
Put $y = 5 + s(x - 3)$ with $s = \frac{27}{10}$ into the equation. We get a polynomial $x^3 - s^2x^2 + \cdots$ with the double zero $3$. The sum of the zeros is $s^2 = \frac{729}{100}$. So the third is $\frac{729}{100} - 6 = \frac{129}{100}$, and $y = 5 - \frac{27}{10} \cdot \frac{171}{100} = \frac{383}{1000}$. Indeed $1.29^3 - 2 = 0.146689 = 0.383^2$.
:::

So there is a new solution in fractions, and from this one again a new one. This never closes, and [there are infinitely many](A:nt.elliptic.eg-cube-minus-two). For with such lines [one can add the points of the curve](A:nt.elliptic.curve). If the row of tangents came back to an earlier point, some multiple of $(3, 5)$ would be the zero of this addition, and the same would be true for the new point. But [then both its coordinates would be whole numbers](A:nt.elliptic.torsion), as Trygve Nagell and Élisabeth Lutz found, and $\frac{129}{100}$ is not. The *whole* numbers with $y^2 = x^3 - 2$ are another matter. Apart from $x = 3$ and $y = \pm5$ none has turned up. May one stop looking? The lines do not tell.

:::read R:dev.nt.quadratic.formulas.every-second-number | Is every other number of a triangle even?
The same triangles, and what a formula promises about even and odd.
:::

# Smaller and smaller
@ How can a solution forbid itself?

Can the two short sides of a right triangle be squares themselves? Then there would be positive whole numbers with
$$x^4 + y^4 = z^2 .$$
Try it.

:::piece misses
:::

*How near can you come if both numbers are at least $2$?*

:::try close
Show that remainders will never settle this equation: whatever $m$ is, there are $x$, $y$, $z$, not all divisible by $m$, for which $x^4 + y^4$ and $z^2$ leave the same remainder on division by $m > 1$.
+++ Ours
Take $x = 1$, $y = m$, $z = 1$. Then $1 + m^4$ and $1$ leave the same remainder.
:::

$7^4 + 5^4 = 55^2 + 1$. A miss by one. Another is $13^4 + 13^4 = 239^2 + 1$. Farther out come $17^4 + 8^4 = 296^2 + 1$ and $239^4 + 104^4 = 58136^2 + 1$. Shall we go on?

We need a new idea. Fermat used it again and again, and it is so simple that one can overlook it. *Positive whole numbers cannot get smaller for ever.* Suppose that from every solution one could make another one, with a smaller $z$. Then from this one a smaller one still, and so on, without end. That is impossible. So there was no solution to begin with. We need not know what a solution looks like. We only need to know what could be done with it.

We have one tool: the formula for all right triangles. And one more small thing.

:::try coprime
Two positive whole numbers without a common factor have a square as product. Show that both are squares. The same holds for three numbers, if no two of them have a common factor.
+++ Ours
A number is a square exactly if each prime occurs in it an even number of times. Each prime of the product divides only one of the factors, and there it occurs as often as in the product. So it occurs an even number of times in each factor.
:::

:::try first
Suppose that $x^4 + y^4 = z^2$ with positive numbers, and that $z$ is as small as possible. Show that $x$ and $y$ have no common factor. Then use the triangle with the sides $x^2$, $y^2$, $z$. What does the formula say if $y$ is the even one?
+++ A hint
If a prime $p$ divides $x$ and $y$, by what can $z$ be divided?
+++ Ours
If $p$ divides $x$ and $y$, then $p^4$ divides $z^2$, so $p^2$ divides $z$, and $\frac xp$, $\frac yp$, $\frac z{p^2}$ is a smaller solution. That was excluded.

So $x^2$, $y^2$, $z$ are the sides of a right triangle without a common factor. One of $x$ and $y$ is even. Call it $y$. So there are $m > n$ without a common factor and not both odd, with
$$x^2 = m^2 - n^2, \quad y^2 = 2mn, \quad z = m^2 + n^2 .$$
:::

Look at the first of these equations: $x^2 + n^2 = m^2$. That is a right triangle again.

:::try again
Use the formula a second time, on $x$, $n$, $m$. What does then become of $y^2 = 2mn$?
+++ A hint
$x$ is odd. So $n = 2rs$ and $m = r^2 + s^2$.
+++ Another hint
Now $y^2 = 4rs(r^2 + s^2)$. Do any two of the three factors have something in common?
+++ Ours
The numbers $x$, $n$, $m$ have no common factor, since $m$ and $n$ have none. And $x$ is odd, because it has no common factor with the even $y$. So $n = 2rs$ and $m = r^2 + s^2$, with $r$ and $s$ without a common factor. Then
$$\left(\frac y2\right)^2 = rs(r^2 + s^2) .$$
A prime that divides $r$ and $r^2 + s^2$ would divide $s$, and the same with $r$ and $s$ exchanged. So no two of the three factors $r$, $s$, $r^2 + s^2$ have a common factor, and all three are squares:
$$r = u^2, \quad s = v^2, \quad r^2 + s^2 = w^2 .$$
:::

And there it stands: $u^4 + v^4 = w^2$. It is the equation with which we began. How large is $w$? We have $w \le w^2 = m < m^2 + n^2 = z$. So this solution is smaller than the smallest one.

:::law Two fourth powers
There are no positive whole numbers with $x^4 + y^4 = z^2$.
:::

This way of proving is called *descent*. In particular $x^4 + y^4 = z^4$ has no solution in positive numbers, for a fourth power is a square. That is the case of exponent $4$ of Fermat's most famous claim.

:::try trap
Why did we not start directly with $x^4 + y^4 = z^4$? Look at the proof and find the place where it would break.
+++ Ours
At the end we get $u^4 + v^4 = w^2$, and nothing says that $w$ is a square again. So from a solution of one equation we would get a solution of *another* one, and could not take a second step. The staircase has to consist of equal steps. *It was easier to prove more.* With the square on the right, what comes out has the shape of what went in.
:::

The near misses now look different. In $7^4 + 5^4 = 55^2 + 1$ the numbers come within one unit of a solution, and there is no staircase under them. The first step already needs the triangle, and there is none.

:::answer 1
Some searches end with a proof. **When may you stop?** Which reasons have you met so far, and what do they have in common?
:::

# One way down
@ What if the staircase ends at a solution?

Now look for three positive whole numbers with
$$x^2 + y^2 + z^2 = 3xyz .$$
One solution is easy: $1, 1, 1$. To get another one, keep two of the numbers and look at the third as unknown. For $z$ this is a quadratic equation, $z^2 - 3xy \cdot z + x^2 + y^2 = 0$, and *a quadratic equation has two solutions.* If one of them is $z$, what is the other?

:::try swap
Show that the other one is $3xy - z$, and that it is again a positive whole number.
+++ Ours
The two solutions of $z^2 - 3xy \cdot z + (x^2 + y^2) = 0$ have the sum $3xy$ and the product $x^2 + y^2$. So the other one is $3xy - z$, a whole number. And as the product is positive and $z$ is positive, it is positive too.
:::

So any of the three numbers can be exchanged, and the result is again a solution. Exchange the same number twice, and you are back.

:::piece tree
:::

*Press a number to exchange it. Climb from $1, 1, 1$ for a while. Then begin with one of the large solutions and find a way down.*

If one always keeps a $1$, one gets $1, 2, 5, 13, 34, 89, \dots$, every second Fibonacci number. The tree branches without end. But does it contain *all* solutions? Somewhere far out there might be a solution that belongs to another tree, with its own small beginning, and one would climb for ever in the first tree without a hint of it.

Climbing gives infinitely many solutions and says nothing about the others. We have to go down.

:::try down
Let $x \le y \le z$ be a solution. Show that the exchanged number $z' = 3xy - z$ is at most $y$, and that both $z' < y$ and $y < z$ unless $x = y = 1$.
+++ A hint
A quadratic polynomial with the zeros $z'$ and $z$ is negative exactly between them. What is its value at $y$?
+++ Ours
Let $f(t) = t^2 - 3xy \cdot t + x^2 + y^2 = (t - z')(t - z)$. Then
$$f(y) = 2y^2 + x^2 - 3xy^2 \le 3y^2 - 3xy^2 = 3y^2(1 - x) \le 0 .$$
There is equality only if $x = y$ and $x = 1$. In all other cases $f(y) < 0$, and $y$ lies strictly between the two zeros. As $y \le z$, this means $z' < y < z$.
:::

So if $x$ and $y$ are not both $1$, the largest number occurs only once, and by exchanging it one gets a solution whose largest number is smaller. This can be repeated, but not for ever. It ends when the two smaller numbers are $1$. Then $z^2 - 3z + 2 = 0$, so $z$ is $1$ or $2$, and from $1, 1, 2$ one more step leads to $1, 1, 1$.

:::law One tree
Every solution of $x^2 + y^2 + z^2 = 3xyz$ in positive whole numbers arises from $1, 1, 1$ by exchanges.
:::

This was found by Andrei Markov, around 1880, and the numbers that occur are named after him. It is a descent as before. But the staircase ends at a solution, and so it does not say "there are none". It says "there are no others".

:::try only
Show that exchanging the smallest or the middle number of $x \le y \le z$ always leads up, to a new number larger than $z$. So there is only one way down.
+++ Ours
Instead of $x$ one gets $3yz - x$. As $x \le z$ and $y \ge 1$, this is at least $3z - z = 2z > z$. Instead of $y$ one gets $3xz - y \ge 3z - z > z$.
:::

So each solution, up to order, has exactly one path to the root, and no two branches ever meet again.

## An island

Is the doubt about other trees exaggerated? Take $x^2 - 2y^2 = 7$. From a solution $(x, y)$ one gets another one, $(3x + 4y,\ 2x + 3y)$.

:::try islands
Check this. Begin with $(3, 1)$ and climb. Then look for a small solution that you miss.
+++ A hint
$(3x + 4y)^2 - 2(2x + 3y)^2 = 9x^2 + 24xy + 16y^2 - 8x^2 - 24xy - 18y^2$.
+++ Ours
The right side is $x^2 - 2y^2$. From $(3, 1)$ one gets $(13, 9)$, then $(75, 53)$, then $(437, 309)$, and so on. The solution $(5, 3)$ never comes. It has its own chain: $(27, 19)$, $(157, 111)$, …
:::

:::try finite
Are there more islands? Undo the step, and find out how far down one can always go.
+++ A hint
The way back is $(3x - 4y,\ 3y - 2x)$. When are both numbers positive, and is the second one smaller than $y$?
+++ Ours
Let $(x, y)$ be a positive solution. We have $9x^2 = 18y^2 + 63 > 16y^2$, so $3x > 4y$. And $4x^2 = 8y^2 + 28$, which is smaller than $9y^2$ as soon as $y^2 > 28$. So for $y \ge 6$ we have $3y > 2x$, and both new numbers are positive. As $x > y$, the second one, $3y - 2x$, is smaller than $y$.

So from each solution one gets down to one with $y \le 5$. For $y = 1, 2, 3, 4, 5$ the number $2y^2 + 7$ is $9, 15, 25, 39, 57$. Only $9$ and $25$ are squares. So there are the chains of $(3, 1)$ and of $(5, 3)$, and no others.
:::

This is how a finite search can be a proof. The search went only up to $5$. But first it was shown that whatever exists above has a trace below.

:::try factor
Why does the number $3$ stand in $x^2 + y^2 + z^2 = 3xyz$? Let $k$ be a positive whole number, and suppose that $x^2 + y^2 + z^2 = kxyz$ has a positive solution. Show that $k = 3$ or $k = 1$.
+++ A hint
Again one can exchange. Take a solution with the smallest possible sum, $x \le y \le z$. Then the other root is not smaller than $z$. So $y$ is not between the two roots.
+++ Another hint
From this follows $2y^2 + x^2 \ge kxy^2$, and so $kx \le 3$. Look at the three cases.
+++ Ours
With $f(t) = t^2 - kxy \cdot t + x^2 + y^2$ and $y \le z \le z'$ we have $f(y) \ge 0$. So $kxy^2 \le 2y^2 + x^2 \le 3y^2$, and $kx \le 3$.

If $kx = 1$, then $k = x = 1$, and $1 + y^2 + z^2 = yz$. That is impossible, because $y^2 + z^2 \ge 2yz$. If $kx = 2$, then $x^2 + y^2 + z^2 = 2yz$, so $(y - z)^2 = -x^2$, which is impossible too. So $kx = 3$, and $k$ is $1$ or $3$. Both occur: $1, 1, 1$ for $k = 3$, and $3, 3, 3$ for $k = 1$.
:::

# It must come
@ Can one know that a search will succeed?

In a street there are houses with the numbers $1, 2, 3, \dots$ on one side. In one of them lives a friend. The house numbers to the left of it have the same sum as those to the right.

:::piece street
:::

*For how many houses can this be? Move the end of the street.*

:::try houses
Let the street have $N$ houses, and let the friend live in number $n$. Which equation do $x = 2N + 1$ and $y = 2n$ satisfy?
+++ A hint
The numbers from $1$ to $N$ have the sum $\frac{N(N+1)}2$. What must you add to twice the left sum?
+++ Ours
Left of $n$ the sum is $\frac{(n-1)n}2$. Twice that plus $n$ is the whole sum: $n^2 = \frac{N(N+1)}2$. Multiply by $8$: $8n^2 = 4N^2 + 4N = (2N+1)^2 - 1$. So $x^2 - 2y^2 = 1$.

In the other direction, if $x^2 - 2y^2 = 1$, then $x$ is odd, and $2y^2 = x^2 - 1$ is divisible by $8$, so $y$ is even. So every solution belongs to a street. From $(3, 2)$ one climbs with the step from before to $(17, 12)$, $(99, 70)$, $(577, 408)$. These belong to the streets with $1$, $8$, $49$ and $288$ houses, and the friend lives in number $1$, $6$, $35$ and $204$.
:::

This is the equation of our search, with $2$ in place of $991$. It is called Pell's equation: $x^2 - dy^2 = 1$, where $d$ is not a square. (If $d = e^2$, then $x^2 - (ey)^2 = 1$, and two squares differ by $1$ only if they are $1$ and $0$.) Where does the step $(3x + 4y, 2x + 3y)$ come from? Multiply:
$$(3 + 2\sqrt2)(x + y\sqrt2) = (3x + 4y) + (2x + 3y)\sqrt2 .$$

So admit numbers $x + y\sqrt d$ with whole $x$ and $y$. Let us call $x^2 - dy^2 = (x + y\sqrt d)(x - y\sqrt d)$ the *norm* of $x + y\sqrt d$. If one multiplies two such numbers, their norms are multiplied too, because the numbers with $-\sqrt d$ are multiplied in the same way. So solutions of Pell's equation are the numbers with norm $1$, and *the product of two solutions is a solution*. From one you get infinitely many. But is there one?

:::try bhaskara
For $d = 61$ the smallest solution is $x = 1\,766\,319\,049$, $y = 226\,153\,980$. Bhāskara found it in the twelfth century, and not by searching up to $226$ million. Begin with $39^2 - 61 \cdot 5^2 = -4$, and let $w = \frac{39 + 5\sqrt{61}}2$. Calculate $w^3$ and $w^6$.
+++ A hint
The norm of $w$ is $-1$. First show that $w^2 = 39w + 1$.
+++ Ours
We have $w\,(w - 39) = \frac{(5\sqrt{61})^2 - 39^2}4 = 1$, so $w^2 = 39w + 1$. Then $w^3 = 39w^2 + w = 1522w + 39 = 29718 + 3805\sqrt{61}$. This has the norm $(-1)^3 = -1$. Its square has the norm $1$:
$$w^6 = (29718^2 + 61 \cdot 3805^2) + 2 \cdot 29718 \cdot 3805\,\sqrt{61} .$$
As $61 \cdot 3805^2 = 29718^2 + 1$, the first number is $2 \cdot 29718^2 + 1 = 1\,766\,319\,049$. The second is $226\,153\,980$.
:::

In 1657 Fermat challenged the mathematicians of Europe with this equation, and with the same number $61$. A machine that tries one $y$ after the other finds it in a moment today, and fails at $991$. How can we be sure that there is a solution for $991$, or for a number $d$ that nobody has ever written down?

## Two that agree

Here are numbers $x + y\sqrt7$ whose norm $k$ is small. Those with the norm $1$ have been left out. We are going to make one.

:::piece pairs
:::

*Choose two with the same norm $k$, and divide one by the other. When does the root get whole numbers?*

:::try divide
Let $x_1 + y_1\sqrt d$ and $x_2 + y_2\sqrt d$ have the same norm $k \neq 0$. Show that the quotient has the norm $1$. And show that its two numbers are whole if $x_1$ and $x_2$ leave the same remainder on division by $k$, and $y_1$ and $y_2$ as well.
+++ A hint
To divide by $x_2 + y_2\sqrt d$, multiply by $x_2 - y_2\sqrt d$ and divide by $k$.
+++ Ours
The quotient is
$$\frac{(x_1x_2 - dy_1y_2) + (x_2y_1 - x_1y_2)\sqrt d}k .$$
Its norm is $\frac kk = 1$, since norms are multiplied. If $x_1$ and $x_2$ leave the same remainder, and $y_1$ and $y_2$ too, then $x_1x_2 - dy_1y_2$ leaves the same as $x_2^2 - dy_2^2 = k$, that is $0$. And $x_2y_1 - x_1y_2$ leaves the same as $x_2y_2 - x_2y_2 = 0$. So $k$ divides both.
:::

So we need two different numbers with the same norm and the same remainders. We shall not look for them. We count.

:::try boxes
Let $d$ not be a square. Show that for every $N$ there are whole numbers $x$ and $y$ with $1 \le y \le N$ and $|x - y\sqrt d| < \frac1N$. How large can the norm of $x + y\sqrt d$ be?
+++ A hint
Look at the $N + 1$ numbers $0, \sqrt d, 2\sqrt d, \dots, N\sqrt d$, and of each only what stands behind the point. Cut the space from $0$ to $1$ into $N$ equal boxes.
+++ Ours
Two of the $N + 1$ numbers fall into the same box. So $i\sqrt d$ and $j\sqrt d$, with $i < j$, differ by a whole number $x$, up to less than $\frac1N$. Put $y = j - i$.

Then $x + y\sqrt d$ is smaller than $2y\sqrt d + \frac1N$ in size, and so the norm is in size smaller than $\frac1N\left(2N\sqrt d + \frac1N\right) \le 2\sqrt d + 1$.
:::

The bound for the norm does not depend on $N$. And there are infinitely many such numbers: $x - y\sqrt d$ is never $0$, because $\sqrt d$ is not a fraction, and so for a larger $N$ the old ones no longer do.

:::try pigeon
Now finish the proof: there is a solution of $x^2 - dy^2 = 1$ with $y \neq 0$.
+++ Ours
We have infinitely many numbers $x + y\sqrt d$, with positive $x$ and $y$, whose norms are whole numbers between $-(2\sqrt d + 1)$ and $2\sqrt d + 1$. (That $x$ is positive holds as soon as $N \ge 1$, for $x > y\sqrt d - 1 \ge \sqrt d - 1 > 0$.) So one norm $k$ occurs infinitely often, and $k \neq 0$. On division by $k$ there are only $k^2$ pairs of remainders. So among infinitely many numbers with the norm $k$ there are two different ones with the same remainders. Their quotient is $u + v\sqrt d$ with whole $u$ and $v$ and the norm $1$.

If $v$ were $0$, then $u = \pm1$, and the two numbers would be equal or opposite. But they are different, and both have positive $x$ and $y$. So $v \neq 0$.
:::

:::law Pell's equation
If the positive whole number $d$ is not a square, then $x^2 - dy^2 = 1$ has a solution in positive whole numbers.
:::

This is the opposite of what we have seen until now. The proof does not say that you may stop. It says that you may *go on*. For $991$ the search was sure to succeed from the beginning, and nothing about it could be seen in the first $10^{28}$ failures. Joseph-Louis Lagrange proved it in the eighteenth century, in another way.

:::try powers
Let $\varepsilon = x + y\sqrt d$ be the smallest solution with positive $x$ and $y$. Show that all others with positive $x$ and $y$ are $\varepsilon^2, \varepsilon^3, \varepsilon^4, \dots$
+++ A hint
Suppose that a solution lies strictly between $\varepsilon^n$ and $\varepsilon^{n+1}$. Divide.
+++ Ours
Let $\beta$ be a solution with $\varepsilon^n < \beta < \varepsilon^{n+1}$. Then $\gamma = \beta\varepsilon^{-n}$ lies between $1$ and $\varepsilon$. As $\varepsilon^{-1} = x - y\sqrt d$ is again a number of our kind with the norm $1$, so is $\gamma = u + v\sqrt d$. And $u - v\sqrt d = \frac1\gamma$ lies between $0$ and $1$. So $2u = \gamma + \frac1\gamma > 0$ and $2v\sqrt d = \gamma - \frac1\gamma > 0$. So $\gamma$ is a solution with positive numbers that is smaller than $\varepsilon$. There is none.
:::

So here, too, one solution gives all the others, and each of them can be reached by going down. The number of digits grows from one solution to the next by about the same amount. How large the *first* one is, is another question. It can be enormous. There is a poem, attributed to Archimedes, about the cattle of the Sun. Whoever counts the herd has to solve an equation of Pell, and the smallest herd that fits has a number with $206\,545$ digits.

# More numbers
@ What if the equation does not come apart?

We still have an open account. $y^2 + 2 = x^3$ has the solution $25 + 2 = 27$. Fermat claimed that there is no other in positive whole numbers. There are infinitely many solutions in fractions, so lines will not help. And remainders cannot say that there are none, since there is one.

If the left side were a product! For $y^2 - 4 = (y-2)(y+2)$ one could look at the factors. But $y^2 + 2$ cannot be taken apart, as long as one has only the ordinary numbers. With $\sqrt2$ we have just seen how useful it is to admit new ones. So admit $r = \sqrt{-2}$, a number with $r^2 = -2$, and calculate with $a + br$, where $a$ and $b$ are whole:
$$(y + r)(y - r) = x^3 .$$

Two ordinary numbers without a common factor whose product is a cube are both cubes. If this holds here too, then
$$y + r = (a + br)^3 .$$

:::try compare
Multiply out, and compare the parts with $r$. Which $a$ and $b$ are possible? Which $x$ and $y$?
+++ A hint
$(a + br)^3 = (a^3 - 6ab^2) + (3a^2b - 2b^3)r$.
+++ Ours
The part with $r$ must be $1$, so $1 = b(3a^2 - 2b^2)$. So $b = \pm1$, and $3a^2 - 2 = \pm1$ with the same sign. For $b = -1$ this would mean $3a^2 = 1$. So $b = 1$ and $a = \pm1$. Then $y = a^3 - 6a = \mp5$, and $x^3 = 27$. So only $x = 3$ and $y = \pm5$ are possible.
:::

That was the whole calculation. From all whole numbers, two lines took us to a single one. But there was an "if".

:::law Fermat's $25$ and $27$
The only whole numbers with $y^2 + 2 = x^3$ are $x = 3$ and $y = \pm5$.
:::

## What the "if" rests on

Give $a + br$ the size $a^2 + 2b^2$, the square of its distance from $0$ if one draws it in the plane. Sizes are multiplied when numbers are multiplied, because this is so for distances. The numbers form a grid of rectangles with the sides $1$ and $\sqrt2$.

:::try nearest
Show that one can divide with a remainder: for all $A$ and $B \neq 0$ of our numbers there is a $Q$ so that $A - QB$ has a smaller size than $B$.
+++ A hint
How far can a point of the plane be from the nearest point of the grid?
+++ Ours
The point farthest from the grid is the middle of a rectangle. Its distance from the corners is half the diagonal, $\frac{\sqrt{1 + 2}}2 = 0.86\ldots$, which is less than $1$. So near the point $\frac AB$ there is a $Q$ of the grid with $\left|\frac AB - Q\right| < 1$. Multiply by $B$: $|A - QB| < |B|$.
:::

With division comes everything that we know from the whole numbers. Euclid's procedure finds the greatest common divisor of two numbers and writes it as a combination of the two. So a prime that divides a product divides one of the factors. And so every number has only one factorisation into primes, up to order and up to the *units*, that is, the numbers that divide $1$. Here these are the numbers of size $1$, and that is only $1$ and $-1$.

:::try complete
Fill the last gap. Let $y^2 + 2 = x^3$. Show that $y + r$ and $y - r$ have no common divisor except $\pm1$. Why does it follow that $y + r$ is a cube?
+++ A hint
Show first that $y$ is odd. What can a common divisor do with the difference $2r$?
+++ Ours
If $y$ were even, $x$ would be even, and $x^3$ would be divisible by $8$. But $y^2 + 2$ would leave $2$ on division by $4$. So $y$ and $x$ are odd.

Let $D$ be a common divisor. It divides the difference $2r$, which has the size $8$. So the size of $D$ divides $8$. It also divides the size of $y + r$, which is $y^2 + 2 = x^3$, an odd number. So $D$ has the size $1$ and is $\pm1$.

In $x^3$ every prime occurs three times, six times, and so on. None occurs in both factors. So in each factor every prime occurs so often that a third of it can be taken, and $y + r$ is a unit times a cube. The units are $1 = 1^3$ and $-1 = (-1)^3$. So $y + r$ is itself a cube.
:::

Three things were used. No common divisors. Units that do no harm. And only one factorisation.

## A solution goes missing

Do the same with $y^2 + 11 = x^3$ and $s = \sqrt{-11}$.

:::try eleven
Suppose that $y + s = (a + bs)^3$ with whole $a$ and $b$. Which solutions do you get? Then test $y = 0, 1, 2, 3, 4$ by hand.
+++ A hint
$(a + bs)^3 = (a^3 - 33ab^2) + (3a^2b - 11b^3)s$.
+++ Ours
From $1 = b(3a^2 - 11b^2)$ follows $b = \pm1$. For $b = 1$ we get $3a^2 = 12$, so $a = \pm2$. For $b = -1$ we get $3a^2 = 10$, and that is impossible. So $y = a^3 - 33a = \mp58$ and $x = a^2 + 11 = 15$. Indeed $58^2 + 11 = 3375 = 15^3$.

A fine solution, which nobody would have guessed. But $4^2 + 11 = 27 = 3^3$, and this one is missing.
:::

*The proof has lost a solution.* The calculation is right, so the "if" is wrong. In the grid of the numbers $a + bs$ the rectangles have the sides $1$ and $\sqrt{11}$, and their middle is $\frac{\sqrt{12}}2 = 1.73\ldots$ away from the corners. The division fails, and with it the rest:
$$27 = 3 \cdot 3 \cdot 3 = (4 + s)(4 - s) .$$
The number $3$ has the size $9$. A proper factor would need the size $3$, and $a^2 + 11b^2$ is never $3$. So $3$ cannot be taken apart, and still it divides neither $4 + s$ nor $4 - s$. There are two different factorisations.

Where is the number whose cube is $4 + s$? Here is the grid, in dark, and in light colour the middles of its rectangles.

:::piece cubes
:::

*Press the points and see where their cubes lie. Which one leads to $4 + s$?*

The middles have to be admitted: all $\frac{a + bs}2$ in which $a$ and $b$ are both even or both odd. Sums of these are again of this kind, and so are products. For instance $h = \frac{1 + s}2$ satisfies $h^2 = h - 3$, with whole numbers. The new grid is closer. No point of the plane is farther than $\frac3{\sqrt{11}} = 0.90\ldots$ from it. So one can divide again, and there is only one factorisation.

:::try both
Now find all whole numbers with $y^2 + 11 = x^3$. You may use that $y + s$ and $y - s$ have no common divisor among the new numbers except $\pm1$, and that $1$ and $-1$ are the only units.
+++ A hint
Let $y + s = \left(\frac{a + bs}2\right)^3$. The part with $s$ gives $b(3a^2 - 11b^2) = 8$.
+++ Ours
The number $b$ divides $8$. We need $3a^2 = 11b^2 + \frac8b$.

- $b = 1$ gives $19$, and $b = -1$ gives $3$, so $a = \pm1$.
- $b = 2$ gives $48$, so $a = \pm4$, and $b = -2$ gives $40$.
- $b = 4$ gives $178$, and $b = -4$ gives $174 = 3 \cdot 58$, but $58$ is no square.
- $b = 8$ gives $705 = 3 \cdot 235$, and $b = -8$ gives $703$. Neither is three times a square.

Finally $x = \frac{a^2 + 11b^2}4$. So $a = \pm1$, $b = -1$ gives $x = 3$, $y = \pm4$. And $a = \pm4$, $b = 2$ gives $x = 15$, $y = \pm58$. There are no others.
:::

:::try apart
Prove what you were allowed to use about common divisors.
+++ Ours
If $y$ were odd, $y^2 + 11$ would leave $4$ on division by $8$, for $y^2$ leaves $1$. But $x$ would be even and $x^3$ divisible by $8$. So $y$ is even and $x$ odd. A common divisor of $y + s$ and $y - s$ divides $2s$, so its size divides $44$. It also divides $y^2 + 11 = x^3$, which is odd. So the size is $1$ or $11$. If it were $11$, then $11$ would divide $x^3$ and so $x$, and also $y^2$ and so $y$. Then $y^2 + 11 = x^3$ would mean that $121$ divides $11$. So the size is $1$.

A unit $\frac{a+bs}2$ has the size $1$, so $a^2 + 11b^2 = 4$, and only $a = \pm2$, $b = 0$ is possible.
:::

One can also go wrong with the units. Among the numbers $a + b\sqrt2$ there are infinitely many of them, for $(3 + 2\sqrt2)(3 - 2\sqrt2) = 1$. The units there are exactly the numbers of norm $1$ or $-1$. So *the solutions of Pell's equation are units*, and they were what led from one solution of $x^2 - 2y^2 = 7$ to infinitely many others.

On 1 March 1847 Gabriel Lamé told the Academy in Paris that he had proved Fermat's claim for all exponents. He took $x^n + y^n$ apart with the complex roots of $1$. Joseph Liouville asked at once whether there was only one factorisation among these numbers. On 24 May he read out a letter from Ernst Eduard Kummer: in general there is not. But Kummer had already found how to repair the loss, by admitting still more. From this repair grew the theory of ideals. Fermat's claim was proved in 1994, by Andrew Wiles with the help of Richard Taylor, in another way.

:::read R:dev.nt.whole.powers.which-numbers-are-whole | Which numbers deserve to be called whole?
Why $\frac{1 + \sqrt{-11}}2$ is admitted and $\frac{1 + \sqrt{-2}}2$ is not.
:::

:::answer 2
Boxes, neighbours, lines, a staircase, more numbers. Each of these has settled an equation for ever, and each breaks somewhere. **When may you stop looking?** Is there one answer for all equations?
:::

# No last place
@ Is there a method for all equations?

In 1900 David Hilbert asked for a method. The method should decide for every equation with whole numbers as coefficients and any number of unknowns, in finitely many steps, whether it can be solved in whole numbers. For one unknown there is one.

:::try one
Find all whole zeros of $x^5 - 7x^3 + 4x - 6$ without a long search.
+++ Ours
If $x$ is a zero, then $6 = x^5 - 7x^3 + 4x$, and the right side is divisible by $x$. So $x$ divides $6$. One has to test $\pm1, \pm2, \pm3, \pm6$. The values are $-8$, $-4$, $-22$, $10$, $60$, $-72$, $6282$, $-6294$. There is no whole zero.
:::

So in one unknown there is a last place. Beyond the constant term nobody has to look. (If that term is $0$, then $0$ is a solution.) For equations of degree two, in any number of unknowns, there is a method as well. Carl Ludwig Siegel published one in 1972. Why should there not be one for all?

## Equations that describe

Until now we have asked what an equation *has*. Ask what it can *say*. Take an equation with a letter $n$ and further unknowns, and collect all $n$ for which it can be solved. In this part the unknowns are the numbers $0, 1, 2, \dots$

:::try say
Which numbers $n \ge 1$ can be written as $n = (x+2)(y+2)$? Which as $n = (x + 1)(2y + 3)$? What does the equation "say" about $n$?
+++ Ours
The first says: $n$ is a product of two numbers from $2$ on, so $n$ is *composite*. The second says: $n$ has an odd divisor that is at least $3$. So $n$ is *not a power of two*, if $1 = 2^0$ counts as one.
:::

And $x^2 - n(y+1)^2 = 1$? By the theorem of Pell's equation it can be solved exactly if $n$ is *not a square*. Here you see how the numbers from $1$ to $100$ report, one after the other, while the search goes on.

:::piece reports
:::

*What do you know about a number that is still silent? Look at the third equation when $y$ has gone up to a thousand, and then when it has gone up to a thousand millions.*

With "yes" the search is reliable. A number that reports belongs to the set for ever. The silence of the others says nothing. Behind the silence of $61$ there was a solution, and behind that of $64$ there is none.

:::try and
Let two equations $P = 0$ and $Q = 0$ be given. Find *one* equation that can be solved exactly if both can be solved at once. Find one for "at least one of the two". Then show: every equation can be replaced by one of degree at most four, with more unknowns.
+++ A hint
When is a sum of two squares $0$? When is a product $0$?
+++ Another hint
For the degree: give $x^2$ a name of its own, $u$. Then $u - x^2 = 0$ is a second equation.
+++ Ours
"Both" is $P^2 + Q^2 = 0$. "At least one" is $P \cdot Q = 0$.

By new names each product of two unknowns gets a letter: $u = x \cdot y$. Name products until the given equation contains only single letters with coefficients. Now there are many equations of degree at most two, which have to hold at once. The sum of their squares is one equation of degree at most four.
:::

So equations can say "and" and "or", and they can say "there is". What can they not say? One would think that they cannot say much: "$n$ is a prime" does not look like an equation, and "$n$ is a power of two" even less.

:::law What equations can say
Whatever set of numbers a program can print, one after the other, if it runs for ever, there is an equation that can be solved for exactly the numbers in this set.
:::

[This theorem](A:logic.diagonal.mrdp) took a long time. Martin Davis, Hilary Putnam and Julia Robinson worked on it for twenty years. In the end a single thing was missing: an equation whose solutions grow as fast as powers do, but not faster by too much. Yuri Matiyasevich found it in 1970, with the Fibonacci numbers. We have seen that growth ourselves. The solutions of $x^2 - dy^2 = 1$ grow like powers, although only squares stand in the equation.

A program can print the primes. So there is an equation for the primes. One was written down in 1976, in $26$ unknowns, one for each letter of the alphabet.

:::try primes
Let $P(n, x, y, \dots) = 0$ be an equation that can be solved exactly if $n$ is a prime. Show that the *positive values* of the polynomial $n\,(1 - P^2)$, for $n, x, y, \dots$ from $0, 1, 2, \dots$, are exactly the primes.
+++ Ours
If $P$ is not $0$, then $P^2 \ge 1$, and the value is $0$ or negative. So a positive value occurs only for $P = 0$. Then the value is $n$, and $n$ is a prime. In the other direction, for every prime $n$ there are $x, y, \dots$ with $P = 0$, and the value is $n$.
:::

## The answer to Hilbert

No program can decide for every program whether it will ever stop. (If there were one, one could write a program that asks it about itself, and then does the opposite.) Give all programs numbers.

:::try hilbert
Use the theorem and this fact to show that there is no method that decides for every equation whether it can be solved.
+++ A hint
Is there a program that prints the numbers of all programs that stop?
+++ Ours
Yes: let the first program run for one step, then the first two for two steps, then the first three for three steps, and so on, and print the number of each one that has stopped. Every program that stops is caught at some time.

So there is an equation $P(n, x, y, \dots) = 0$ that can be solved exactly if the program with the number $n$ stops. If a method could decide for each $n$ whether this equation can be solved, it would decide whether the program stops. There is no such method, and so there is none for equations.

(This was about unknowns from $0, 1, 2, \dots$ But each of these is a sum of four squares of whole numbers, by a theorem of Lagrange, and each such sum is one of them. Replace each unknown by four squares. Then the same holds for all whole numbers, positive or negative.)
:::

So the question with which we began has an answer that one can prove. Say that a *stopping rule* calculates from each equation a number $B$ with this promise: if there is any solution, then there is one in which every unknown lies between $-B$ and $B$.

:::try rule
Show that there is no stopping rule.
+++ Ours
If there were one, one could decide for every equation whether it can be solved. Calculate $B$, and try the finitely many possibilities from $-B$ to $B$. If nothing is found, there is nothing. But there is no such method.
:::

This says something about size. Whatever bound one calculates from the equation, *there are equations that can be solved and whose smallest solution lies beyond it.* The $29$ digits for $991$ and the $206\,545$ digits of the cattle were harmless. For Pell's equation there is a stopping rule, since one can read off from the proof how far one has to go at most. For all equations together there is none.

But perhaps one need not search for a *number*. In parallel, one could search for a proof.

:::try two
Two machines work on the same equation. The first tries all numbers. The second tries all texts, and tests whether one of them is a proof, according to fixed rules, that there is no solution. The rules are such that a program can test a proof, and that only true statements can be proved. What follows?
+++ A hint
Suppose that one of the two machines always comes to an end.
+++ Ours
Then we would have a method: wait until one of the two stops. If the first one stops, there is a solution, and if the second one stops, there is none. But there is no method. So there is an equation for which *neither* machine ever stops. It has no solution, since the first machine would find it. And that it has none cannot be proved by these rules.
:::

So for whatever rules one chooses, there is an equation without a solution about which the rules are silent. With other rules one may be able to prove it, and then another equation takes its place. Kurt Gödel found this kind of silence in 1931. Here one can see it as an equation: numbers, added and multiplied, and nothing found.

:::read R:dev.nt.places.quartic.one-sign-too-many | Where does the principle fail?
For one equation of degree two with only squares and mixed products, remainders and the real numbers together decide. This is about the first place where they no longer do.
:::

# Your turn
@ What is above that has no trace below?

Which of the ideas fits, you have to find out yourself. In each case the end is certain.

## Four problems

:::try mordell
**Seven more than a cube.** The equation $y^2 = x^3 + 7$ has resisted every divisor that you tried. Show that it has no solution in whole numbers.
+++ A hint
Show first that $x$ is odd. Then add $1$ on both sides. $x^3 + 8$ comes apart.
+++ Another hint
$x^2 - 2x + 4 = (x-1)^2 + 3$. Which remainder does it leave on division by $4$? So what kind of prime divides it? Can such a prime divide $y^2 + 1$?
+++ Ours
If $x$ were even, $y^2$ would leave $7$ on division by $8$, and no square does. So $x$ is odd. Now
$$y^2 + 1 = x^3 + 8 = (x + 2)(x^2 - 2x + 4) .$$
The last factor is $(x - 1)^2 + 3$. It is positive and leaves $3$ on division by $4$, since $x - 1$ is even. Not all its primes can leave $1$, for then it would leave $1$ too. It is odd, so it has a prime factor $p$ that leaves $3$. This $p$ divides $y^2 + 1$.

So $y^2$ leaves the same remainder as $-1$ on division by $p$. Raise both to the power $\frac{p-1}2$, which is odd. Then $y^{p-1}$ leaves the same as $-1$. But by Fermat's theorem it leaves $1$, because $p$ does not divide $y$. As $p > 2$, that is a contradiction.
:::

:::try harmony
**Octave, fifth, fourth, tone.** Halve a string and you hear the octave, $2 : 1$. The fifth is $3 : 2$, the fourth $4 : 3$, the whole tone $9 : 8$. In each pair two numbers stand side by side that have no prime factors except $2$ and $3$. Philippe de Vitry, who composed and wrote about music, wondered in the fourteenth century whether there are more such pairs. Levi ben Gerson proved in 1342 that there are none. Prove it.
+++ A hint
Two neighbours have no common factor. So one is a power of $2$ and the other a power of $3$.
+++ Another hint
For $3^a = 2^b + 1$ look at the remainder on division by $4$, and then take $3^a - 1$ apart.
+++ Ours
Two neighbours have no common factor, so one is $2^b$ and the other is $3^a$.

Let $2^b = 3^a + 1$. A power of $3$ leaves $1$ or $3$ on division by $8$, so $2^b$ leaves $2$ or $4$. So $b$ is $1$ or $2$, and we have the pairs $1, 2$ and $3, 4$.

Let $3^a = 2^b + 1$. For $b = 0$ this is $2$, and that is no power of $3$. For $b = 1$ we have the pair $2, 3$. For $b \ge 2$ the power $3^a$ leaves $1$ on division by $4$. So $a$ is even, $a = 2c$, and $2^b = (3^c - 1)(3^c + 1)$. Both factors are powers of $2$, and they differ by $2$. So they are $2$ and $4$, and $3^a = 9$. That is the pair $8, 9$.
:::

:::try ratio
**Always a square.** Let $a$ and $b$ be positive whole numbers such that $ab + 1$ divides $a^2 + b^2$. For $a = 8$, $b = 2$ the quotient is $\frac{68}{17} = 4$. For $a = 27$, $b = 3$ it is $\frac{738}{82} = 9$. Show that the quotient is always a square.
+++ A hint
Keep the quotient $k$ and the number $b$, and exchange $a$.
+++ Another hint
Among all solutions of $a^2 + b^2 = k(ab + 1)$ for this $k$, with numbers from $0, 1, 2, \dots$, take the one with the smallest sum. What if $b$ is not $0$?
+++ Ours
Let $k$ be the quotient, and let $a \ge b$ be the solution of $a^2 + b^2 = k(ab+1)$ in numbers from $0, 1, 2, \dots$ with the smallest sum. If $b = 0$, then $k = a^2$, and we are done. Suppose that $b > 0$.

The equation $t^2 - kb \cdot t + b^2 - k = 0$ has the solution $a$ and the other solution $a' = kb - a = \frac{b^2 - k}a$. It is a whole number. If it were negative, then $a'b + 1 \le 0$, and $a'^2 + b^2 = k(a'b + 1)$ would not be positive, but it is. So $a' \ge 0$. And $a' < \frac{b^2}a \le b \le a$. So $(a', b)$ is a solution with a smaller sum. That is a contradiction. So $b = 0$, and $k$ is a square.

This was a problem of the International Olympiad of 1988, and it is remembered as an especially hard one.
:::

:::try area
**In the margin.** Fermat wrote one proof in the margin of his copy of Diophantus that is complete. It says: the area of a right triangle with whole sides is never a square. Find it.
+++ A hint
Descent. You may assume that the sides have no common factor. Then the area is $mn(m+n)(m-n)$.
+++ Another hint
All four factors are squares. Let $m + n = r^2$ and $m - n = s^2$. Look at $u = \frac{r + s}2$ and $v = \frac{r - s}2$.
+++ Ours
Suppose that there are such triangles, and take one with the shortest long side. If the sides had a common factor $g$, one could divide them by $g$, the area by $g^2$, and it would remain a square. So they have none, and the short sides are $2mn$ and $m^2 - n^2$. The area is $mn(m+n)(m-n)$. As $m$ and $n$ have no common factor and are not both odd, no two of these four numbers have a common factor. So all are squares: $m = p^2$, $n = q^2$, $m + n = r^2$ and $m - n = s^2$. The numbers $r$ and $s$ are odd, so $u = \frac{r+s}2$ and $v = \frac{r-s}2$ are positive whole numbers. Then
$$u^2 + v^2 = \frac{r^2 + s^2}2 = m = p^2 .$$
So $u$, $v$, $p$ are the sides of a right triangle. Its area is $\frac{uv}2 = \frac{r^2 - s^2}8 = \frac n4 = \left(\frac q2\right)^2$. Two odd squares differ by a multiple of $8$, so $2n = r^2 - s^2$ is divisible by $8$, and $n = q^2$ by $4$. So $\frac q2$ is a whole number, and the area is a square. But the long side $p$ is at most $p^2 = m$, and this is less than $m^2 + n^2$. So the new triangle is smaller than the smallest.
:::

## Still open

**The largest number.** In the tree of Markov, does the largest of the three numbers determine the two others? Georg Frobenius remarked on this in 1913. In 2026 all solutions whose largest number has at most $500\,000$ digits were tested by computer, and none contradicts it. After all that has been said here, one knows what this proves.

**Three cubes.** Is $114$ a sum of three cubes, if negative numbers are allowed? For $42$ the answer was found in 2019, with three numbers of $17$ digits. Remainders exclude only the numbers that leave $4$ or $5$ on division by $9$. For $114$ no solution is known, and no reason why there should be none.

**Degree three.** For degree two there is a method. For degree four there is none, because every equation can be brought to this degree. For degree three it is not known whether there is one, not even for three unknowns.

**Fractions.** Is there a method that decides whether an equation can be solved in *fractions*? For a long time this was one of the great open questions about equations. In the autumn of 2026 two papers appeared that answer it with no. They are being examined.

:::answer 3
**When may you stop looking for a solution?** Answer for the last time, and give an example for each part of your answer.
:::

:::ours
**Our answer.** When you have found one, or when you have a reason that speaks about *all* numbers. The search itself never gives this reason, however long it takes. For $x^2 - 991y^2 = 1$ nothing is found among all positive $y$ with up to $28$ digits, and then there is a solution.

The reasons that we found have one thing in common. Each brings something infinite down to something that can be surveyed. Remainders put all numbers into a few boxes. Two neighbouring squares lock in all large ones. The lines through one point bring all solutions to one list, that of the fractions. The staircase leads from each solution to a smaller one, and so one has to search only at the foot. There one finds nothing, or a single root, or two islands. And if one admits more numbers, the equation comes apart, and one compares finitely many factors.

Sometimes counting shows the opposite, that one may *not* stop, because a solution must come.

But there is no rule that says for every equation how far one has to look. This is a theorem. Every reason fits some equations and breaks at others, and for each set of rules that a machine can apply, and that never excludes a solution which exists, there are equations without a solution about which it is silent. So one may stop when one has understood *this* equation.
:::

:::found
- A search that finds nothing for $28$ digits, and then succeeds
- Remainders and neighbouring squares, two ways to exclude infinitely many numbers at once
- All right triangles with whole sides, from the lines through one point
- That two fourth powers never add up to a square, by descent
- The tree of all solutions of $x^2 + y^2 + z^2 = 3xyz$, and an equation with two families
- That Pell's equation always has a solution, by counting, and what all solutions are
- All squares that become cubes if one adds $2$ or $11$, and how a proof can lose a solution
- Equations that say "composite", "not a square" and "prime"
- That there is no stopping rule for all equations
- An equation without a solution for every honest set of rules, about which the rules are silent
:::
