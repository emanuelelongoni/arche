title: Almost whole
question: Which numbers are whole in a larger field?
design: whole-numbers
needs: square roots, powers, equations with several solutions; complex numbers and their absolute value; polynomials with whole coefficients, and that symmetric expressions in the solutions are polynomials in the coefficients; determinants in the sixth chapter; limits of sequences
colour: #00563f
form: chapters

# Powers that come close
@ Why should the power of such a number be nearly whole?

Take a calculator and the number $2 + \sqrt3 = 3.7320508\dots$ There is nothing whole about it. Multiply it by itself again and again:
$$\begin{aligned}&3.73205 && 13.92820 && 51.98076\\ &193.99485 && 723.99862 && 2701.99963\end{aligned}$$
The tenth power is $524173.999998$. Each power comes nearer to a whole number than the one before. Do the same with $\frac32$, and you get $57.665$ for the tenth power. Nothing of the kind happens.

:::piece powers
:::

*Choose a number and an exponent.* The marks show how far each power is from the nearest whole number. Which of the numbers do as $2 + \sqrt3$ does, and which do not?

:::try why
Find the reason. Why are the powers of $2 + \sqrt3$ nearly whole, and always a little *less* than a whole number?
+++ A hint
What is $(2 + \sqrt3)^2 + (2 - \sqrt3)^2$?
+++ Another hint
How large is $2 - \sqrt3$?
+++ Ours
If one multiplies out $(2 + \sqrt3)^n$, one gets $a + b\sqrt3$ with whole numbers $a$ and $b$. Then $(2 - \sqrt3)^n = a - b\sqrt3$, since only the sign of $\sqrt3$ has changed. The sum is $2a$, a whole number. But $2 - \sqrt3 = 0.2679\dots$, and its powers go to $0$. They are exactly what is missing.
:::

So beside the number that we see there is a second one that we do not see, its *companion* $2 - \sqrt3$. Together they make something whole. The companion gets smaller and smaller, and in the end our number has to be nearly whole by itself.

One can produce the whole numbers without any root. Let $s_n = (2 + \sqrt3)^n + (2 - \sqrt3)^n$. Both numbers solve $x^2 = 4x - 1$. So their powers satisfy $x^{n+2} = 4x^{n+1} - x^n$, and the sums do too:
$$s_{n+2} = 4s_{n+1} - s_n , \qquad 2,\ 4,\ 14,\ 52,\ 194,\ 724,\ 2702,\ \dots$$

:::try odd
Cut off everything after the point in $(2 + \sqrt3)^n$. Show that the whole number that is left is odd for every $n \ge 1$.
+++ A hint
What do you know about the numbers $s_n$ modulo $2$?
+++ Ours
We have $s_0 = 2$ and $s_1 = 4$, and by the rule $s_{n+2} = 4s_{n+1} - s_n$ all $s_n$ are even. Since $0 < (2 - \sqrt3)^n < 1$, the number $(2 + \sqrt3)^n$ lies between $s_n - 1$ and $s_n$. So the whole part is $s_n - 1$, and it is odd.
:::

:::try nines
What are the first $99$ digits after the point in $(\sqrt2 + \sqrt3)^{200}$? No machine is needed, except for one logarithm.
+++ A hint
Square $\sqrt2 + \sqrt3$ first.
+++ Another hint
The companion of $5 + 2\sqrt6$ is $5 - 2\sqrt6 = 0.10102\dots$ What is its hundredth power, about?
+++ Ours
$(\sqrt2 + \sqrt3)^{200} = (5 + 2\sqrt6)^{100}$. The sum of this and $(5 - 2\sqrt6)^{100}$ is whole. Here $5 - 2\sqrt6 = \frac1{5 + 2\sqrt6}$, and $\log_{10}(5 - 2\sqrt6) = -0.99559\dots$ So what is missing is $10^{-99.559\dots}$, which is less than $10^{-99}$. So the first $99$ digits after the point are all $9$.
:::

:::try others
Explain what the piece shows for $1 + \sqrt2$, for $1 + \sqrt3$ and for $3 + \sqrt3$.
+++ Ours
The companion of $1 + \sqrt2$ is $1 - \sqrt2 = -0.414\dots$ Its powers go to $0$ with changing signs. So the powers of $1 + \sqrt2$ lie by turns below and above the whole number.

The companion of $1 + \sqrt3$ is $-0.732\dots$ It is less than $1$ too, in absolute value, but its powers go to $0$ more slowly. So one has to wait longer.

The companion of $3 + \sqrt3$ is $3 - \sqrt3 = 1.267\dots$ The sums are still whole, but the powers of the companion grow. They say nothing about the distance to the nearest whole number.
:::

Two things have come together here. The companions have to be *small*, and the sum of the powers has to be *whole*. For $\frac{1 + \sqrt5}2$ the second is true in spite of the fraction: one gets $1, 3, 4, 7, 11, 18, \dots$ For $\frac{1 + \sqrt3}2$ it is not: here the sum of the squares is $2$, and the sum of the third powers is $\frac52$. So the one is somehow whole, and the other is not.

:::answer 0
A first answer, however rough. **Which numbers are whole in a larger field?** A field is a collection of numbers in which one can add, subtract, multiply and divide, such as all $a + b\sqrt5$ with fractions $a$ and $b$. Which of these would you call whole, and why not simply those with whole $a$ and $b$?
:::

:::found
- The powers of $2 + \sqrt3$ are nearly whole, because the powers of its companion $2 - \sqrt3$ are what is missing
- For this the companion has to be less than $1$ in absolute value
- And the sums of the powers have to be whole, as they are for $\frac{1 + \sqrt5}2$, but not for $\frac{1 + \sqrt3}2$
:::

# Companions
@ For which numbers are the sums of the powers whole?

A number such as $\sqrt[3]2$ or $\frac{1 + \sqrt5}2$ solves an equation with fractions as coefficients. Among all these equations take the shortest, the one with the lowest degree, and divide it by its leading coefficient. *The other solutions of the shortest equation are the companions of the number.* A fraction has no companions. The number $\sqrt[3]2$ has two, and they are not real. They have the same absolute value as $\sqrt[3]2$, but another direction.

A number is called *whole* if it solves an equation
$$x^n + c_1x^{n-1} + \dots + c_{n-1}x + c_n = 0$$
with whole numbers $c_1, \dots, c_n$. The coefficient in front of $x^n$ has to be $1$.

This word has to earn its place. The number $\frac{1 + \sqrt5}2$ is whole, since it solves $x^2 - x - 1 = 0$. The ordinary fractions that are whole are [the ordinary whole numbers](A:grp.chars.integers) and no others. To find out whether a number is whole one need not try all equations. [The shortest one decides](A:nt.whole.minimal): its coefficients have to be whole.

:::try halves
Is $\frac{1 + \sqrt3}2$ whole? For which odd numbers $d$ that are not squares is $\frac{1 + \sqrt d}2$ whole?
+++ Ours
The shortest equation of $\frac{1 + \sqrt d}2$ is $x^2 - x + \frac{1 - d}4 = 0$. So the number is whole exactly if $d$ leaves $1$ on division by $4$. It is so for $5$, $13$, $17$, $21$ and $-3$, and not for $3$.
:::

Now to the sums. Let $\alpha_1, \dots, \alpha_n$ be all solutions of such an equation with whole coefficients, and $s_k = \alpha_1^k + \dots + \alpha_n^k$.

:::law Sums of powers
Let $\alpha_1, \dots, \alpha_n$ be the solutions of an equation with whole coefficients and the leading coefficient $1$, each as often as it occurs. Then $\alpha_1^k + \dots + \alpha_n^k$ is a whole number for every $k \ge 0$.
:::

:::try table
Prove it. Write a square table with whole entries that has $\alpha_1, \dots, \alpha_n$ as its eigenvalues.
+++ A hint
The table for $x^3 = ax^2 + bx + c$ describes what happens if one multiplies $1, x, x^2$ by $x$ and replaces $x^3$.
+++ Another hint
[The sum of the diagonal entries of $M^k$](A:lin.charpoly.trace-sum) is the sum of the $k$-th powers of the eigenvalues.
+++ Ours
Multiplication by $x$ sends $1$ to $x$, $x$ to $x^2$, and so on, and $x^{n-1}$ to $x^n$, which the equation replaces by $-c_1x^{n-1} - \dots - c_n$. This gives a table $M$ with the entries $0$, $1$ and $-c_i$. Its characteristic polynomial is our polynomial, so its eigenvalues are $\alpha_1, \dots, \alpha_n$.

All entries of $M^k$ are whole. So the sum of its diagonal entries is whole, and this is $\alpha_1^k + \dots + \alpha_n^k$. For $k = 0$ the sum is $n$.
:::

In the other direction each whole table has whole numbers as its eigenvalues, since its characteristic polynomial has the leading coefficient $1$. So [whole numbers in our sense are just the eigenvalues of whole tables](A:grp.chars.integers). From this it follows that sums and products of whole numbers are whole. That is not at all clear from the equations alone.

:::piece disc
:::

*Choose an equation and an exponent.* The picture shows the circle with the radius $1$ and the powers of the companions. The line above it gives the power of the largest solution and the sum of all.

:::try cubic
The equation $x^3 = x + 1$ has one real solution $\rho = 1.3247\dots$ Show that both companions lie inside the circle. Calculate $s_0, \dots, s_{10}$.
+++ A hint
What is the product of the three solutions? The companions are not real, so they are mirror images of each other.
+++ Ours
The product of the solutions of $x^3 - x - 1 = 0$ is $1$. For $x = 1$ the left side is negative and for $x = 2$ it is positive, so there is a solution $\rho$ between. The [discriminant](A:ring.roots.discriminant) is $4 - 27 = -23$, so the other two solutions are not real, and they are $\beta$ and $\bar\beta$. So $\rho|\beta|^2 = 1$ and $|\beta| = \frac1{\sqrt\rho} < 1$.

From $x^{k+3} = x^{k+1} + x^k$ follows $s_{k+3} = s_{k+1} + s_k$. The beginning is $s_0 = 3$, $s_1 = 0$, and $s_2 = 0^2 - 2 \cdot (-1) = 2$. So one gets
$$3,\ 0,\ 2,\ 3,\ 2,\ 5,\ 5,\ 7,\ 10,\ 12,\ 17 .$$
:::

Look at this list for a while. In the places $2, 3, 5, 7$ there stand $2, 3, 5, 7$. In the places $4, 6, 8, 9, 10$ there stand $2, 5, 10, 12, 17$.

:::law Primes in the sums
Let $s_k$ be the sum of the $k$-th powers of all solutions of an equation with whole coefficients and the leading coefficient $1$. If $p$ is a prime, then $s_p \equiv s_1$ modulo $p$.
:::

:::try prime
Prove it. What does it say for $2 + \sqrt3$?
+++ A hint
Multiply out $(\alpha_1 + \dots + \alpha_n)^p$. Which coefficients are divisible by $p$?
+++ Another hint
The rest, divided by $p$, is a whole number in our sense. And it is a fraction.
+++ Ours
In $(\alpha_1 + \dots + \alpha_n)^p$ every term that is not a pure power $\alpha_i^p$ has a coefficient $\frac{p!}{k_1! \cdots k_n!}$ with all $k_i < p$. So it is divisible by $p$. So $s_1^p - s_p = p \cdot \gamma$, where $\gamma$ is a sum of products of the $\alpha_i$. So $\gamma$ is whole. But $\gamma = \frac{s_1^p - s_p}p$ is an ordinary fraction, and so it is an ordinary whole number. And $s_1^p \equiv s_1$ modulo $p$ by Fermat's theorem.

For $2 + \sqrt3$ it says that $(2 + \sqrt3)^p + (2 - \sqrt3)^p$ leaves the same remainder as $4$ on division by $p$.
:::

Here the larger world of whole numbers has proved something about ordinary ones. For $x^3 = x + 1$ we have $s_1 = 0$. So $p$ divides $s_p$ for every prime. If $n$ does not divide $s_n$, then $n$ is not a prime. Does this test catch every number that is not a prime? For a long time it looks like that. The first that passes without being a prime is $271441 = 521^2$.

:::read R:dev.nt.whole.powers.which-numbers-are-whole | Which numbers deserve to be called whole?
There the same numbers are recognised by something else: none of their powers needs a new denominator.
:::

:::found
- A number is whole if it solves an equation with whole coefficients and the leading coefficient $1$
- These are the eigenvalues of whole tables, and sums and products of them are whole again
- The sum of the $k$-th powers of all solutions is an ordinary whole number, and for a prime $p$ it leaves the same remainder modulo $p$ as the sum itself
:::

# Never small all round
@ How near to zero can a whole number be?

Between $0$ and $1$ there is no ordinary whole number. In the larger world this is no longer true. Since $\sqrt2 - 1 = 0.414\dots$, the number $(\sqrt2 - 1)^{10} = 3363 - 2378\sqrt2$ is less than $\frac1{6000}$. By higher powers one comes as near to $0$ as one likes. So is there nothing left of the gap?

Look at the companion. It is $3363 + 2378\sqrt2$, nearly $7000$. The one is small and the other is large, and the product is $1$.

:::law Never small all round
Let $\alpha$ be a whole number other than $0$, and let $\alpha_1, \dots, \alpha_n$ be $\alpha$ and its companions. Then
$$|\alpha_1| \cdot |\alpha_2| \cdots |\alpha_n| \ge 1 .$$
So they cannot all be less than $1$ in absolute value.
:::

:::try gap
Prove it. Then show: if $a$ and $b$ are ordinary whole numbers, not both $0$, then
$$|a + b\sqrt2| \ge \frac1{|a| + |b|\sqrt2} .$$
+++ A hint
Up to the sign, the product of all solutions is the last coefficient of the equation.
+++ Ours
The product is $\pm c_n$, where $c_n$ is the last coefficient of the shortest equation. It is a whole number. It is not $0$, for otherwise $x$ could be cancelled and the equation would not be the shortest, unless it is $x = 0$. So its absolute value is at least $1$.

If $b = 0$, the claim is $|a| \ge \frac1{|a|}$, which is true. If $b \neq 0$, the companion of $a + b\sqrt2$ is $a - b\sqrt2$, and the law says $|a + b\sqrt2| \cdot |a - b\sqrt2| \ge 1$. The second factor is at most $|a| + |b|\sqrt2$.
:::

So the gap between $0$ and $1$ is still there. One has to look at the number from all sides at once. Many proofs about whole numbers end like this. One has a number that is whole, and one shows that it is small together with all its companions. Then it is $0$.

What if none of them is larger than $1$? Then the product allows only that all have the absolute value exactly $1$. The numbers $i$ and $-1$ are of this kind, and all solutions of $x^k = 1$. Are there others?

:::law All on the circle
Let $\alpha \neq 0$ be a whole number such that $\alpha$ and all its companions have an absolute value of at most $1$. Then $\alpha^k = 1$ for some $k \ge 1$.
:::

This is a theorem of Leopold Kronecker. Its proof uses nothing but counting.

:::try finite
Let $n$ be fixed. Show that there are only finitely many whole numbers of degree $n$ (the degree of the shortest equation) such that the number and its companions have an absolute value of at most $1$.
+++ A hint
How large can the coefficients of the equation be?
+++ Ours
The coefficient $c_k$ is, up to the sign, the sum of all products of $k$ different solutions. There are $\binom nk$ such products, and each has an absolute value of at most $1$. So $|c_k| \le \binom nk$. So there are only finitely many equations, and each has at most $n$ solutions.
:::

:::try kronecker
Finish the proof with the numbers $\alpha, \alpha^2, \alpha^3, \dots$
+++ A hint
Which equation has the solutions $\alpha_1^k, \dots, \alpha_n^k$?
+++ Ours
The number $\alpha^k$ solves $(x - \alpha_1^k)\cdots(x - \alpha_n^k) = 0$. The coefficients of this equation are symmetric in $\alpha_1, \dots, \alpha_n$, with whole coefficients. So they are polynomials in $c_1, \dots, c_n$ with whole coefficients, and they are whole. So $\alpha^k$ is whole, and its companions are among the $\alpha_i^k$. They all have an absolute value of at most $1$, and the degree is at most $n$.

There are only finitely many such numbers. So two of the powers are equal, $\alpha^j = \alpha^{j+k}$ with $k \ge 1$, and since $\alpha \neq 0$ we have $\alpha^k = 1$.
:::

It is essential that the number is whole. The number $\frac{3 + 4i}5$ has the absolute value $1$, and so has its companion $\frac{3 - 4i}5$.

:::try turn
Show that no power of $\frac{3 + 4i}5$ is $1$. What does this say about turning by the angle of the triangle with the sides $3$, $4$ and $5$?
+++ Ours
If $\alpha^k = 1$, then $\alpha$ solves $x^k - 1 = 0$, and so it is whole. But the shortest equation of $\frac{3 + 4i}5$ is $x^2 - \frac65x + 1 = 0$, and it has a coefficient that is not whole. So the number is not whole. Multiplication by it is a turn by the angle with the cosine $\frac35$. So one never comes back to the beginning, however often one turns.
:::

There is a version for real numbers, and we shall need it.

:::law Inside two
Let $\alpha$ be a whole number such that $\alpha$ and all its companions are real and lie between $-2$ and $2$, the ends included. Then $\alpha = 2\cos(360° \cdot r)$ with some fraction $r$. In the other direction each such number has this property.
:::

:::try two
Prove the first sentence. Take a complex number $z$ with $z + \frac1z = \alpha$.
+++ A hint
Where do the solutions of $z^2 - \alpha z + 1 = 0$ lie if $-2 \le \alpha \le 2$?
+++ Another hint
Multiply the polynomials $x^2 - \alpha_ix + 1$ for all $i$.
+++ Ours
For real $\alpha_i$ with $-2 \le \alpha_i \le 2$ the solutions of $x^2 - \alpha_ix + 1 = 0$ are $\frac{\alpha_i \pm i\sqrt{4 - \alpha_i^2}}2$, and they have the absolute value $1$. The product of all polynomials $x^2 - \alpha_ix + 1$ is symmetric in the $\alpha_i$. So it has whole coefficients, and the leading one is $1$. The number $z$ solves this equation. So $z$ is whole, and all its companions are among the solutions, and so they have the absolute value $1$. By Kronecker's theorem $z^k = 1$ for some $k$. So $z$ has the angle $360° \cdot r$ with a fraction $r$, and $\alpha = z + \frac1z = z + \bar z = 2\cos(360° \cdot r)$.
:::

:::try twoback
Prove the second sentence.
+++ A hint
If $z^k = 1$, what is known about the companions of $z$? Which numbers can be companions of $z + \frac1z$?
+++ Ours
Let $z^k = 1$ and $\alpha = z + \frac1z = z + z^{k-1}$. This is a sum of whole numbers, and so it is whole. Consider the product of all $x - (w + w^{k-1})$, where $w$ runs through the $k$ solutions of $w^k = 1$. It is symmetric in the $w$, so its coefficients are whole. So the companions of $\alpha$ are among the numbers $w + w^{k-1} = w + \bar w = 2\cos$ of an angle, and these are real and lie between $-2$ and $2$.
:::

:::read R:dev.nt.whole.norm.what-ordinary-integers-know | What does the product of all companions know?
There this product, the norm, is calculated from a table, and it decides which whole numbers have a whole inverse.
:::

:::answer 1
**Which numbers are whole in a larger field?** You now have an exact definition, and you have seen something that whole numbers cannot do. Say both in your own words.
:::

:::found
- The product of a whole number other than zero and all its companions has an absolute value of at least $1$
- If none of them lies outside the circle with the radius $1$, the number is zero or one of its powers is $1$
- The whole numbers with all companions real and between $-2$ and $2$ are the numbers $2\cos(360° \cdot r)$ with a fraction $r$
:::

# Whoever comes near
@ Can powers come near to whole numbers for another reason?

If a real number $\alpha > 1$ is whole and all its companions lie inside the circle, then its powers come nearer and nearer to whole numbers. This is the reason that we have found. Is it the only one? Perhaps there are other numbers whose powers come near, for a reason that we have not seen.

Begin with $\frac32$. Its powers are never whole, but they might come near again and again, and nearer and nearer. Write $\left(\frac32\right)^n = g_n + e_n$, where $g_n$ is the nearest whole number, so that $|e_n| \le \frac12$.

:::try threehalves
Show that infinitely often $|e_n| \ge \frac15$.
+++ A hint
Calculate $2g_{n+1} - 3g_n$.
+++ Another hint
This number is whole. What if it is less than $1$ in absolute value for all $n$ from some place on?
+++ Ours
From $2\left(\frac32\right)^{n+1} = 3\left(\frac32\right)^n$ we get $2g_{n+1} - 3g_n = 3e_n - 2e_{n+1}$. If $|e_n| < \frac15$ for all $n \ge N$, the right side is less than $\frac35 + \frac25 = 1$ in absolute value. But the left side is whole. So it is $0$, and $g_{n+1} = \frac32g_n$ for all $n \ge N$. So $g_{N+k} = \left(\frac32\right)^kg_N$, and $2^k$ divides $g_N$ for every $k$. So $g_N = 0$. But $g_N$ is the whole number nearest to $\left(\frac32\right)^N > 1$, and it is at least $1$.
:::

The trick is worth keeping. *The nearest whole numbers satisfy the same equation as the powers, up to a small error. But a small error between whole numbers is no error.* This is enough for a complete answer, for all numbers that solve any equation with whole coefficients. Such numbers are called *algebraic*.

:::law Whoever comes near
Let $\alpha > 1$ be a real algebraic number, and suppose that the distance from $\alpha^n$ to the nearest whole number goes to $0$. Then $\alpha$ is whole, and all its companions are less than $1$ in absolute value.
:::

Charles Pisot wrote about these numbers in 1938 in his thesis, after Axel Thue and G. H. Hardy, and today they [bear his name](https://en.wikipedia.org/wiki/Pisot%E2%80%93Vijayaraghavan_number). The proof goes in three steps. Let
$$f(x) = a_dx^d + \dots + a_1x + a_0$$
be the shortest equation of $\alpha$, multiplied so that all coefficients are whole. Let $\alpha = \alpha_1, \alpha_2, \dots, \alpha_d$ be its solutions. They are different from each other. And write $\alpha^n = g_n + e_n$ with the nearest whole number $g_n$, so that $e_n$ goes to $0$.

:::try exact
First step. Show that $a_dg_{n+d} + \dots + a_1g_{n+1} + a_0g_n = 0$ for all $n$ from some $N$ on.
+++ Ours
For the powers of $\alpha$ this sum is $\alpha^nf(\alpha) = 0$. So for the $g_n$ it is $-(a_de_{n+d} + \dots + a_0e_n)$. This goes to $0$. But it is a whole number for each $n$. So it is $0$ from some place on.
:::

For the second step divide $f(x)$ by $x - \alpha_j$. The quotient is $q_j(x) = b_{d-1}x^{d-1} + \dots + b_0$, where the coefficients $b_k$ are polynomials in $\alpha_j$ with whole coefficients, *the same polynomials for each $j$*. One sees this when one carries out the division. Further $q_j(\alpha_j) = f^\prime(\alpha_j) \neq 0$, and $q_j(\alpha_i) = 0$ for $i \neq j$. For $n \ge N$ put
$$u_j(n) = b_{d-1}g_{n+d-1} + \dots + b_0g_n .$$

:::try filter
Second step. Show that $u_j(n+1) = \alpha_ju_j(n)$. Then show that $u_1(n) = \alpha^nf^\prime(\alpha)$.
+++ A hint
$x\,q_j(x) = \alpha_jq_j(x) + f(x)$.
+++ Another hint
What does one get if one puts the powers $\alpha^n$ in place of the numbers $g_n$? And how large is the difference?
+++ Ours
Replace each power $x^k$ in $x\,q_j(x) = \alpha_jq_j(x) + f(x)$ by $g_{n+k}$. This gives $u_j(n+1) = \alpha_ju_j(n) + 0$, by the first step.

With $\alpha^{n+k}$ in place of $g_{n+k}$ the sum is $\alpha^nq_j(\alpha)$. For $j = 1$ this is $\alpha^nf^\prime(\alpha)$. So $u_1(n) - \alpha^nf^\prime(\alpha)$ is a sum of finitely many terms $-b_ke_{n+k}$ with fixed $b_k$, and it goes to $0$. But both $u_1(n)$ and $\alpha^nf^\prime(\alpha)$ are multiplied by $\alpha$ if $n$ grows by $1$. So the difference is multiplied by $\alpha > 1$ in each step. It can go to $0$ only if it is $0$ all the time.
:::

:::try finish
Third step. Show that $|\alpha_j| < 1$ for $j \ge 2$. Then show that $\alpha$ is whole.
+++ A hint
The equation $u_1(N) = \alpha^Nf^\prime(\alpha)$ is an equation for $\alpha$ with whole coefficients. Who else satisfies it?
+++ Another hint
For the second part solve $u_1(n) = \alpha^nf^\prime(\alpha)$ for $\alpha^n$, and ask for the denominators.
+++ Ours
Every equation with whole coefficients that $\alpha$ satisfies is satisfied by its companions, since the shortest equation divides it. So $u_j(N) = \alpha_j^Nf^\prime(\alpha_j)$, and by the second step $u_j(n) = \alpha_j^nf^\prime(\alpha_j)$ for all $n \ge N$.

For $j \ge 2$ the sum with $\alpha^{n+k}$ in place of $g_{n+k}$ is $\alpha^nq_j(\alpha) = 0$. So $u_j(n)$ is a sum of the terms $-b_ke_{n+k}$, and it goes to $0$. Since $f^\prime(\alpha_j) \neq 0$, the powers $\alpha_j^n$ go to $0$, and $|\alpha_j| < 1$.

And $\alpha^n = \frac{b_{d-1}}{f^\prime(\alpha)}g_{n+d-1} + \dots + \frac{b_0}{f^\prime(\alpha)}g_n$ for $n \ge N$. The factors in front of the whole numbers do not depend on $n$. Each is a combination of $1, \alpha, \dots, \alpha^{d-1}$ with fractions. So all powers $\alpha^n$ can be written with one common denominator as such combinations. [This is the case only for whole numbers.](A:nt.whole.powers)
:::

So from nothing but the observation "the powers come near to whole numbers" it follows that $\alpha$ solves an equation with the leading coefficient $1$, and where all other solutions lie. *To be almost whole again and again, one has to be whole, in the larger sense.*

## On the rim

What if a companion lies neither inside nor outside the circle, but exactly on it? This happens. The equation
$$x^4 = x^3 + x^2 + x - 1$$
has the solution $\alpha = 1.7220\dots$ With $x$ also $\frac1x$ solves it, as one sees after dividing by $x^2$. So $\frac1\alpha$ is a companion, and it lies inside. The other two lie on the circle. By the law the powers of $\alpha$ do not come nearer and nearer to whole numbers. But they do not stay away either.

:::try rim
Let $\alpha > 1$ be whole, let all companions have an absolute value of at most $1$, and let some of them be exactly on the circle. Show that infinitely many powers of $\alpha$ are as near to a whole number as one likes.
+++ A hint
Let $\beta_1, \dots, \beta_r$ be the companions on the circle. Look for an exponent $k$ for which *all* $\beta_j^k$ are near to $1$.
+++ Another hint
Divide the circle into small arcs, and sort the exponents by the arcs in which $\beta_1^k, \dots, \beta_r^k$ lie. What do two exponents in the same class tell you?
+++ Ours
Divide the circle into $m$ equal arcs. There are $m^r$ ways to distribute $\beta_1^k, \dots, \beta_r^k$ among them. So among infinitely many exponents there are infinitely many with the same distribution. For two of them, $k < l$, the powers $\beta_j^k$ and $\beta_j^l$ lie in the same arc. Dividing by $\beta_j^k$ is a turn, so $\beta_j^{l - k}$ is at most one arc away from $1$, for every $j$. If $k$ is fixed and $l$ grows, the exponents $n = l - k$ become as large as one likes.

For such $n$ the sum $\beta_1^n + \dots + \beta_r^n$ is near to $r$, and the powers of the companions inside the circle are near to $0$. The sum of all powers is a whole number $s_n$. So $\alpha^n$ is near to the whole number $s_n - r$.
:::

So such a number is almost whole now and then, at irregular times, for ever. It has companions that go round the circle like hands of a clock, and each time when all hands stand nearly at $12$, the power is nearly whole. These numbers were studied by Raphaël Salem.

## The smallest

There are many numbers whose powers come nearer and nearer to whole numbers. Each ordinary whole number from $2$ on belongs to them, and also $\frac{1 + \sqrt5}2 = 1.618\dots$ and $\rho = 1.3247\dots$ with $\rho^3 = \rho + 1$. One would expect that there are some as near to $1$ as one likes. But [Carl Ludwig Siegel showed](https://en.wikipedia.org/wiki/Pisot%E2%80%93Vijayaraghavan_number) that $\rho$ is the smallest of all.

:::found
- The powers of $\frac32$ are infinitely often at least $\frac15$ away from every whole number
- An equation between powers becomes an exact equation between the nearest whole numbers, because a small whole number is zero
- So if the powers of an algebraic number $\alpha > 1$ come nearer and nearer to whole numbers, $\alpha$ is whole and all its companions lie inside the circle
- If some companions lie on the circle and none outside, the powers are nearly whole again and again, but not always
:::

# Counting in the golden base
@ Can one count with a base that is not an ordinary whole number?

We write numbers with the base ten, and machines use the base two. Let us take the base $\varphi = \frac{1 + \sqrt5}2 = 1.618\dots$ The places are worth $\dots, \varphi^2, \varphi, 1, \frac1\varphi, \frac1{\varphi^2}, \dots$, and only the digits $0$ and $1$ are allowed. How would one write the number two?

Since $\varphi^2 = \varphi + 1$, each place is worth as much as the two places after it together. So $100$ and $011$ mean the same.

:::try counting
Write $2$, $3$, $4$ and $5$ in this base.
+++ A hint
In one place one has to write $1$ and $1$. Break up one of them: $1 = 0.11$.
+++ Ours
$1 = 0.11$, so $2 = 1.11$. And $011 = 100$ gives $2 = 10.01$. Indeed $\varphi + \frac1{\varphi^2} = 1.618\ldots + 0.381\ldots = 2$.

Then $3 = 11.01 = 100.01$ and $4 = 101.01$. For $5$ there are two in the last place before the point: $102.01$. Since $2 = 10.01$, this is $100 + 10.01 + 0.01 = 110.02$. And $0.02 = 2 \cdot \frac1{\varphi^2}$ is $2 = 10.01$ shifted by two places, so it is $0.1001$. So $5 = 110.1001 = 1000.1001$.
:::

:::piece golden
:::

*Choose a number.* The beads show in which places a $1$ stands. Is there always an end on the right? That is not clear at all. In the base ten $\frac13$ has no end. Why should two, three, or a million have one, if the base is irrational?

:::law The golden base
Every positive number $a + b\varphi$ with whole numbers $a$ and $b$ can be written in the base $\varphi$ with finitely many digits $0$ and $1$, without two $1$s next to each other.
:::

The digits are found as always. Divide by a power of $\varphi$ until the number $x$ lies between $0$ and $1$, with $0$ allowed. Then multiply by $\varphi$ and write down the whole part as the next digit. Go on with what is left. Each step is
$$x \to \varphi x - d, \qquad d = 0 \text{ or } 1 .$$
If at some time $0$ is left, we are done.

:::try neighbours
Show that in this way never two $1$s come one after the other. Why does $x$ remain of the form $a + b\varphi$ with whole $a$ and $b$, also after dividing by $\varphi$?
+++ Ours
If the digit is $1$, then $\varphi x - 1 < \varphi - 1 = \frac1\varphi$ is left. Times $\varphi$ this is less than $1$, and so the next digit is $0$.

The product $\varphi(a + b\varphi) = a\varphi + b(\varphi + 1) = b + (a + b)\varphi$ has the form again. And $\frac1\varphi = \varphi - 1$, so division by $\varphi$ is multiplication by $\varphi - 1$.
:::

Now look at the companion. That of $\varphi$ is $\varphi^\prime = 1 - \varphi = -\frac1\varphi$, and that of $x = a + b\varphi$ is $x^\prime = a + b\varphi^\prime$. What does the companion do while we write down digits? It goes
$$x^\prime \to -\frac{x^\prime}\varphi - d .$$
Our number is stretched by $\varphi$ and cut off. Its companion is *shrunk* by $\varphi$ and pushed by at most $1$.

:::try bounded
Show that only finitely many different numbers can be left in the course of this. So from some place on the remainders go round in a circle.
+++ A hint
If $x$ and $x^\prime$ are both bounded, what about $a$ and $b$?
+++ Ours
We have $|x^\prime_{k+1}| \le \frac{|x^\prime_k|}\varphi + 1$. If $|x^\prime_k| \le C$ with a $C \ge \varphi^2$, then $\frac C\varphi + 1 \le C$, since $C\left(1 - \frac1\varphi\right) = \frac C{\varphi^2} \ge 1$. So all $x^\prime$ remain below a bound $C$. And $0 \le x < 1$.

From $x - x^\prime = b(\varphi - \varphi^\prime) = b\sqrt5$ we see that $b$ is bounded, and then $a = x - b\varphi$ too. So there are only finitely many possible remainders. Since each remainder determines the next one, they go round in a circle as soon as one comes back.
:::

So the digits either end or repeat, as for the fractions in the base ten. It remains to show that the only circle is the one that consists of $0$.

:::try circle
Let $x$ belong to a circle. Show that $-\varphi \le x^\prime \le 1$. Find all $x = a + b\varphi$ with $0 \le x < 1$ and $-\varphi \le x^\prime \le 1$, and finish the proof.
+++ A hint
On a circle one can go *back* as far as one likes. What was the companion made of?
+++ Another hint
$1 + \frac1{\varphi^2} + \frac1{\varphi^4} + \dots = \varphi$ and $\frac1\varphi + \frac1{\varphi^3} + \dots = 1$.
+++ Ours
Let $d_0$ be the last digit before $x$, $d_1$ the one before that, and so on. Going back we find
$$x^\prime = -d_0 + \frac{d_1}\varphi - \frac{d_2}{\varphi^2} + \frac{d_3}{\varphi^3} - \dots$$
The rest after $k$ steps goes to $0$, since the companions are bounded and are divided by $\varphi^k$. All digits are $0$ or $1$. So $x^\prime$ lies between $-\left(1 + \frac1{\varphi^2} + \dots\right) = -\varphi$ and $\frac1\varphi + \frac1{\varphi^3} + \dots = 1$.

Then $b\sqrt5 = x - x^\prime$ lies between $-1$ and $1 + \varphi = 2.618\ldots$, so $b = 0$ or $b = 1$. For $b = 0$ it follows that $x = a = 0$. For $b = 1$ we need $0 \le a + \varphi < 1$, so $a = -1$ and $x = \varphi - 1 = \frac1\varphi$. The next step from there gives $\varphi \cdot \frac1\varphi - 1 = 0$, and from $0$ one never comes back to $\frac1\varphi$. So $\frac1\varphi$ does not belong to a circle. So $0$ is the only number on a circle, and the digits end.
:::

The proof looks at $x$ from two sides at once. On one side a number between $0$ and $1$ says nothing, as there are infinitely many $a + b\varphi$ there. But together with its companion it lies in a small field of a grid, and there are only two points in it.

:::try half
What about $\frac12$? Show that every positive fraction has digits in this base that end or repeat. Find those of $\frac12$.
+++ A hint
Write the remainders as $\frac{a + b\varphi}q$ with a fixed $q$.
+++ Ours
If $x = \frac{a + b\varphi}q$, then the next remainder has the same form with the same $q$. The companions are bounded as before, and so $a$ and $b$ are. So there are only finitely many remainders, and the digits end or repeat.

For $\frac12$: times $\varphi$ is $0.809\ldots$, digit $0$. Times $\varphi$ is $1.309\ldots$, digit $1$, and $0.309\ldots$ is left. Times $\varphi$ is exactly $\frac{\varphi^3}2 - \varphi = \frac{2\varphi + 1}2 - \varphi = \frac12$, digit $0$, and $\frac12$ is left. So $\frac12 = 0.010\,010\,010\dots$
:::

What was needed for all this? That $\varphi$ is whole, so that the remainders stay on the grid, and that its companion is less than $1$ in absolute value, so that they stay in a bounded part of it. It is the same pair of conditions as before.

:::found
- In the base $\varphi$ every positive number $a + b\varphi$ with whole $a$ and $b$ has finitely many digits
- While a number is stretched and cut, its companion is shrunk, so only finitely many remainders are possible
- The positive fractions have digits that end or repeat, such as $\frac12 = 0.010010\dots$
:::

# Rooms for families
@ How many whole numbers have all their companions in one short interval?

Call a whole number together with all its companions a *family*. Let us ask for families in which all members are real. How much room do they need on the line?

In the interval from $0$ to $1$, the ends included, there are infinitely many whole numbers in the larger sense, such as $\sqrt2 - 1$. But families?

:::try unit
Show that the only families that lie completely between $0$ and $1$, the ends included, are $0$ and $1$, each alone.
+++ Ours
Let $\alpha_1, \dots, \alpha_n$ be a family in this interval, and not just $0$. Then no member is $0$, since $0$ is alone in its family. The product of all members is at least $1$. But no member is larger than $1$. So all are equal to $1$, and $1$ is alone in its family.
:::

:::piece room
:::

*Choose the left end and the length of the interval.* Each row shows a family that lies completely in the interval. All families with up to four members are searched for. Make the interval longer, step by step.

It seems that there are only a few. For the length $4$ we know something already. The interval from $-2$ to $2$ contains the numbers $2\cos(360° \cdot r)$, and these are infinitely many families, with as many members as you like. Is $4$ perhaps an accident?

:::law A room shorter than four
Let an interval on the line be given whose length is less than $4$. Then only finitely many families of real whole numbers lie completely in it.
:::

This goes back to Issai Schur and George Pólya. The idea is a struggle between two forces. Different members of a family may not be too close to each other, all in all, since a certain product of their differences is an ordinary whole number. But in a short interval many points have to be close to each other.

:::try polynomials
First a tool. For each $k \ge 1$ there is a polynomial $C_k$ with the leading coefficient $1$ and the degree $k$ for which $C_k\left(z + \frac1z\right) = z^k + \frac1{z^k}$. Show this. How large is $|C_k(x)|$ at most, if $-2 \le x \le 2$?
+++ A hint
Multiply $z^k + \frac1{z^k}$ by $z + \frac1z$.
+++ Ours
Let $C_1 = x$ and $C_2 = x^2 - 2$. From $\left(z + \frac1z\right)\left(z^k + \frac1{z^k}\right) = z^{k+1} + \frac1{z^{k+1}} + z^{k-1} + \frac1{z^{k-1}}$ one gets $C_{k+1} = x\,C_k - C_{k-1}$, and the leading coefficient remains $1$.

If $-2 \le x \le 2$, then $x = z + \frac1z$ with $|z| = 1$. So $|C_k(x)| = \left|z^k + \frac1{z^k}\right| \le 2$.
:::

So $C_k$ has the leading coefficient $1$ and still remains below $2$ on an interval of the length $4$. If the interval has the length $4q$ with $q < 1$, shrink everything. With the middle $m$ of the interval put $T_k(x) = q^kC_k\left(\frac{x - m}q\right)$. This has the leading coefficient $1$ again, and $|T_k(x)| \le 2q^k$ in the interval. So these polynomials become smaller and smaller there.

:::try determinant
Let $\alpha_1, \dots, \alpha_n$ be a family in the interval. Let $D$ be the determinant of the table with the entries $\alpha_i^k$, where $i = 1, \dots, n$ and $k = 0, \dots, n - 1$. Show that $D^2$ is a whole number other than $0$, and that
$$|D| \le n! \cdot 2^{n-1} \cdot q^{1 + 2 + \dots + (n-1)} .$$
+++ A hint
A determinant does not change if one adds multiples of columns to another column.
+++ Another hint
What happens to $D$ if two members change places?
+++ Ours
If two members of the family change places, two rows are exchanged, and $D$ changes its sign. So $D^2$ is symmetric in the members, and it is an ordinary whole number. It is not $0$, because [$D$ is the product of all differences](A:lin.exterior.vandermonde) $\alpha_j - \alpha_i$ with $i < j$, and the members are different.

Since $T_k$ has the leading coefficient $1$, the column with the entries $T_k(\alpha_i)$ comes from the column $\alpha_i^k$ by adding multiples of earlier columns. So $D$ is also the determinant of the table with the entries $T_k(\alpha_i)$, where the column for $k = 0$ consists of ones. Multiplied out, $D$ is a sum of $n!$ products. Each contains one number from each column. So each product is at most $2q \cdot 2q^2 \cdots 2q^{n-1}$ in absolute value.
:::

:::try few
Finish the proof.
+++ A hint
Which grows faster, $n!$ or $q^{-n^2/4}$?
+++ Ours
Since $D^2$ is a whole number other than $0$, we have $|D| \ge 1$. So $1 \le n! \cdot 2^{n-1} \cdot q^{n(n-1)/2}$. Since $n! \cdot 2^{n-1} \le (2n)^n$, the right side is at most
$$\left(2n \cdot q^{(n-1)/2}\right)^n .$$
For $q < 1$ the number $2n \cdot q^{(n-1)/2}$ goes to $0$ as $n$ grows. So the inequality is possible only for $n$ below a bound. And for each $n$ there are only finitely many families in the interval, since the coefficients of their equations are bounded.
:::

The whole number $D^2$ is called the *discriminant* of the family. Up to a square factor it also says how densely the whole numbers of a field lie. That a whole number other than $0$ cannot be less than $1$ has here the consequence that families need room.

What is beyond $4$? Raphael Robinson proved that [every interval longer than $4$](https://arxiv.org/abs/1812.11869) contains infinitely many families. So the border is exactly at $4$. For intervals of the length exactly $4$ he could decide the question only if their ends are ordinary whole numbers.

## On the average

Now let all members be positive. How small can their average be?

:::try average
Show that the average of a family of positive whole numbers is at least $1$, and that it is $1$ only for the number $1$.
+++ Ours
By the [inequality between the two means](A:ana.ineq.amgm) the average is at least the $n$-th root of the product. The product is at least $1$. If the average is $1$, there is equality in both places. Then all members are equal and their product is $1$, so the family consists of $1$.
:::

But that is not the end. The family of $\frac{3 + \sqrt5}2$ has the average $\frac32$. Which averages are possible at all?

:::try cosines
Let $p$ be an odd prime. Show that the numbers $4\cos^2\frac{180° \cdot k}p$ for $k = 1, \dots, \frac{p - 1}2$ have the average $2 - \frac2{p - 1}$. They form a family. What is it for $p = 5$?
+++ A hint
$4\cos^2\beta = 2 + 2\cos2\beta$. What is the sum of all $2\cos\frac{360° \cdot k}p$ for these $k$?
+++ Ours
The $p$ solutions of $z^p = 1$ have the sum $0$. Without $1$ the sum is $-1$, and $z$ and $\bar z$ together give $2\cos\frac{360° \cdot k}p$. So the sum of these cosines is $-1$, and the sum of the numbers $4\cos^2\frac{180° \cdot k}p = 2 + 2\cos\frac{360° \cdot k}p$ is $2 \cdot \frac{p - 1}2 - 1$. Divide by $\frac{p - 1}2$.

For $p = 5$ it is $\frac32$, and the numbers are $\frac{3 \pm \sqrt5}2$. That the numbers form one family and not several comes from the fact that [the solutions of $z^p = 1$ other than $1$ are companions of each other](A:fld.galois.cyclotomic).
:::

So there are infinitely many families with an average below $2$. Is $2$ the border, so that only finitely many lie below $1.99$, for example? This was asked for a long time. In 2021 Alexander Smith [found infinitely many](https://arxiv.org/abs/2111.12660) below $1.8984$. Below $1.8$ there are [only finitely many](https://arxiv.org/abs/2401.03252). Where the border lies exactly is not known.

:::read R:dev.nt.whole.discriminant.have-we-found-all | How does one know that no whole number is missing?
There the discriminant belongs to a whole field, and it proves that a list of whole numbers is complete.
:::

:::answer 2
**Which numbers are whole in a larger field?** What can one say about a whole number if one looks at its whole family and not at it alone?
:::

:::found
- The interval from $-2$ to $2$ contains infinitely many families, and each interval shorter than $4$ only finitely many
- The reason is the square of the product of all differences in a family, an ordinary whole number that is not zero
- A family of positive numbers has an average of more than $1$, unless it is the number $1$
:::

# Three halves
@ What happens if a number is not whole?

For algebraic numbers we know now when the powers come nearer and nearer to whole numbers. But there are far more real numbers, and most of them solve no equation at all. And even for algebraic numbers the law says only what does *not* happen. What do the powers of $\frac32$ do, if they do not come near?

:::piece halves
:::

*Choose a base.* Each row shows the part after the point of a power, from left to right between $0$ and $1$. For $\frac32$ the calculation is exact.

Nobody can say much about this picture. It looks as if the points were thrown at random. Probably every small interval is hit again and again. That is not proved, not even for a single interval of your choice, if it is short.

## Near for ever, without a reason

First a warning. The powers of an algebraic number come near to whole numbers only for the reason that we know. But "near" meant that the distance goes to $0$. If one is content with a fixed small distance, the picture is quite different.

:::law As near as you wish
For every $\delta$ with $0 < \delta < \frac12$ there are more real numbers $\alpha > 1$ than one can put in a list for which *each* power $\alpha, \alpha^2, \alpha^3, \dots$ has at most the distance $\delta$ from a whole number.
:::

:::try nest
Prove it. Construct $\alpha$ by intervals that lie in each other. In the interval number $n$ the power $x^n$ runs exactly from $m - \delta$ to $m + \delta$, for some whole number $m$.
+++ A hint
If $u^n = m - \delta$ and $v^n = m + \delta$, how large is $v^{n+1} - u^{n+1}$ at least?
+++ Another hint
An interval of length $3$ contains $[k - \delta, k + \delta]$ for at least two whole numbers $k$.
+++ Ours
Begin with a whole number $m$ so large that $2\delta(m - \delta) \ge 3$, and with the interval from $m - \delta$ to $m + \delta$.

Let an interval from $u$ to $v$ be given with $u^n = m_n - \delta$ and $v^n = m_n + \delta$. Then
$$v^{n+1} - u^{n+1} \ge u(v^n - u^n) = 2\delta u \ge 3 ,$$
since $u$ is not less than the left end of the first interval. So while $x$ runs from $u$ to $v$, the power $x^{n+1}$ runs through an interval of length at least $3$. In it there are $[k - \delta, k + \delta]$ for at least two whole numbers $k$. Choose one of them. It belongs to a smaller interval for $x$, and so it goes on.

[There is a number that lies in all intervals.](A:ana.line.nested) It has the property. In each step we had two choices that exclude each other. Different choices give different numbers, and the infinite sequences of choices between two things cannot be put in a list.
:::

Only as many algebraic numbers exist as one can put in a list. So most of the numbers in this law are not algebraic. Their powers are nearly whole for ever, by mere choice, without any companion that could explain it. Only if the distance goes to $0$ does the law about companions begin to speak, and we have it only for algebraic numbers.

## Mahler's numbers

One can also multiply the powers of $\frac32$ by a fixed number. Kurt Mahler asked in 1968: is there a number $\xi > 0$ such that the part after the point of
$$\xi, \quad \tfrac32\xi, \quad \left(\tfrac32\right)^2\xi, \quad \left(\tfrac32\right)^3\xi, \quad \dots$$
is *always* less than $\frac12$? Nobody has found one, and nobody has shown that there is none. But one can say something.

:::try mahler
Show that in each interval from $m$ to $m + 1$, without the end $m + 1$, there is at most one such number.
+++ A hint
Write $\left(\frac32\right)^n\xi = m_n + r_n$ with a whole number $m_n$ and $0 \le r_n < \frac12$. What is $m_{n+1}$ if $m_n$ is even? And if it is odd?
+++ Ours
We have $m_{n+1} + r_{n+1} = \frac32m_n + \frac32r_n$, and $0 \le \frac32r_n < \frac34$.

If $m_n$ is even, $\frac32m_n$ is whole, and so $m_{n+1} = \frac32m_n$. If $m_n$ is odd, $\frac32m_n$ is a whole number plus $\frac12$. Then $\frac12 + \frac32r_n$ lies between $\frac12$ and $\frac54$. The part after the point is less than $\frac12$, so this must be at least $1$. So $m_{n+1} = \frac{3m_n + 1}2$.

So $m_0$ determines all $m_n$. And since $\left(\frac23\right)^nr_n$ goes to $0$, the number $\xi$ is the limit of $\left(\frac23\right)^nm_n$. So $m_0$ determines $\xi$.
:::

So everything hangs on a simple game with ordinary whole numbers. Begin with $m$. If it is even, multiply it by $\frac32$, and if it is odd, take $\frac{3m + 1}2$.

:::try game
Suppose that $\xi$ is such a number. Show that in its game two odd numbers never come one after the other, and that after a while there is always an odd number again.
+++ A hint
What does $m_{n+1} = \frac{3m_n + 1}2$ say about $r_{n+1}$ and $r_n$?
+++ Ours
If $m_n$ is odd, then $\frac12 + \frac32r_n = 1 + r_{n+1}$. So $r_n = \frac13 + \frac23r_{n+1} \ge \frac13$. If $m_{n+1}$ were odd too, then $r_{n+1} \ge \frac13$, and so $r_n \ge \frac13 + \frac29 = \frac59 > \frac12$. That is not allowed.

If all numbers were even from some place on, each would be $\frac32$ times the one before, and the number at this place would be divisible by every power of $2$. So it would be $0$. Going back, an odd $m$ gives $\frac{3m + 1}2 \neq 0$ and an even one $\frac{3m}2$, so all numbers before would be $0$ too, and $m_0 = 0$. Then $r_{n+1} = \frac32r_n$ for all $n$, and with $\xi > 0$ this grows beyond $\frac12$ at last. That is not allowed.
:::

So for a beginning $m$ one only has to play until two odd numbers come one after the other, and then there is no such $\xi$ between $m$ and $m + 1$. From $1$ one gets $1, 2, 3, 5$. There are $3$ and $5$ next to each other. Whatever beginning one tries, two odd neighbours come quite soon. But "whatever one tries" is not "always".

Companions have explained why some powers are nearly whole. Where there are no companions, we have only the whole numbers themselves and their remainders, and that is much less.

:::found
- For each small distance there are very many numbers all of whose powers are at least so near to whole numbers, without any reason
- Whether some multiple of the powers of $\frac32$ always has a part after the point below $\frac12$ is not known
- In each interval between neighbouring whole numbers there is at most one such multiple, and it comes from a game with even and odd numbers
:::

# Your turn
@ Who are the companions, and where do they lie?

In each of the following problems there is a number that one sees and at least one that one does not see.

## Four problems

:::try doubling
**Powers of two.** Let $n \ge 1$. Show that the first whole number above $(3 + \sqrt5)^n$ is divisible by $2^n$.
+++ A hint
$3 + \sqrt5 = 2 \cdot \frac{3 + \sqrt5}2$.
+++ Ours
The companion $3 - \sqrt5 = 0.763\dots$ lies between $0$ and $1$. So $(3 + \sqrt5)^n + (3 - \sqrt5)^n$ is a whole number, and it is the first one above $(3 + \sqrt5)^n$. It is $2^n$ times the sum of the $n$-th powers of $\frac{3 + \sqrt5}2$ and $\frac{3 - \sqrt5}2$. These solve $x^2 - 3x + 1 = 0$, and so this sum is whole.
:::

:::try field
**One in each field.** Let $d \ge 2$ be a whole number that is not a square. Show that among the numbers $a + b\sqrt d$ with whole $a$ and $b \neq 0$ there is an $\alpha > 1$ whose powers come nearer and nearer to whole numbers. Find one for $d = 7$ whose powers always lie *below* the nearest whole number.
+++ A hint
Choose $b = 1$ and an $a$ for which the companion is small.
+++ Ours
Let $a$ be the whole part of $\sqrt d$. Then $\alpha = a + \sqrt d > 1$ has the companion $a - \sqrt d$, which lies between $-1$ and $0$. So the sums of the powers are whole, and the powers of the companion go to $0$.

If the companion is positive, the powers lie below. For this take the next larger $a$. For $d = 7$ this is $3 + \sqrt7$ with the companion $3 - \sqrt7 = 0.354\dots$
:::

:::try product
**A product.** Show that the powers of $\varphi = \frac{1 + \sqrt5}2$ and those of $1 + \sqrt2$ come nearer and nearer to whole numbers, but not those of the product $\varphi(1 + \sqrt2)$.
+++ A hint
Which companions has the product? One can change the signs of $\sqrt5$ and $\sqrt2$ independently.
+++ Ours
The companions $-0.618\dots$ and $-0.414\dots$ are less than $1$ in absolute value.

Let $\varphi^\prime = -\frac1\varphi$. The product $\varphi(1 + \sqrt2)$ and the three numbers $\varphi^\prime(1 + \sqrt2)$, $\varphi(1 - \sqrt2)$, $\varphi^\prime(1 - \sqrt2)$ solve an equation of degree four with whole coefficients. Here $\varphi^\prime(1 + \sqrt2) = -1.492\dots$ It is a companion of the product: a symmetry of the field of all $a + b\sqrt2 + c\sqrt5 + d\sqrt{10}$ with fractions changes the sign of $\sqrt5$ and keeps $\sqrt2$. So the product is a whole number, but one of its companions lies outside the circle. By the law "Whoever comes near" the distances do not go to $0$.
:::

:::try equal
**Squares on the average.** Let $\alpha \neq 0$ be a whole number, and let $\alpha_1, \dots, \alpha_n$ be $\alpha$ and its companions. Show that the average of the numbers $|\alpha_i|^2$ is at least $1$. When is it exactly $1$?
+++ A hint
Use the inequality between the two means, and Kronecker's theorem for the second part.
+++ Ours
The product of the $|\alpha_i|^2$ is at least $1$. So their average is at least $1$, by the inequality between the two means. If it is $1$, there is equality, so all $|\alpha_i|^2$ are equal, and they are equal to $1$. By Kronecker's theorem $\alpha^k = 1$ for some $k \ge 1$. In the other direction, if $\alpha^k = 1$, all companions solve $x^k = 1$ too, and they have the absolute value $1$. So the average is $1$ exactly for the solutions of the equations $x^k = 1$.
:::

## Still open

- **Without an equation.** Is there a number $\alpha > 1$ that solves no equation with whole coefficients and whose powers still come nearer and nearer to whole numbers? Hardy asked a question of this kind [about a century ago](https://arxiv.org/abs/1904.00590). It is known that all such numbers, if they exist, fit in a single list. Nobody knows one.
- **Three halves.** Does Mahler's number $\xi$ exist? [Nobody knows](https://en.wikipedia.org/wiki/Mahler%27s_3/2_problem).
- **Just outside the circle.** Let $\alpha \neq 0$ be whole, and not a solution of any $x^k = 1$. Multiply all members of the family that lie outside the circle. By Kronecker's theorem the result is larger than $1$. Can it come as near to $1$ as one likes? Derrick Henry Lehmer asked this in 1933. The smallest value that is known is $1.17628\dots$, and it is still his. It belongs to an equation of degree ten with one solution outside the circle and eight on it. [In October 2026 the question was open](https://arxiv.org/abs/2610.30277).
- **Small on the average.** Where exactly lies the border below which there are only finitely many families of positive numbers? Calculations of 2026 place it between [$1.8022$](https://arxiv.org/abs/2609.29298) and [$1.8055$](https://teorth.github.io/optimizationproblems/constants/86a.html).

:::answer 3
Without looking at what you wrote before: **Which numbers are whole in a larger field?** And what does one learn from the companions?
:::

:::ours
Those that solve an equation with *ordinary whole coefficients and the leading coefficient $1$*. The same numbers are the eigenvalues of tables with whole entries. So they can be added and multiplied, and an ordinary fraction among them is an ordinary whole number.

Seen alone such a number shows nothing of its being whole. It can lie as near to $0$ as one likes, and its digits look like those of any other. One has to look at the whole family, the number together with its companions. Each symmetric expression in the family is an ordinary whole number, and an ordinary whole number that is less than $1$ in absolute value is $0$.

From this everything else has come. The sums of the powers are whole, so the powers of a number are nearly whole if its companions are small. Among the algebraic numbers that is the only reason. Not all members of a family can be small, unless the number is $0$. If none lies outside the circle with the radius $1$, the number is $0$ or one of its powers is $1$. And many members cannot crowd in a short interval.
:::

:::found
- Being whole is a property of the family, not of the digits of one number
- All symmetric expressions in a family are ordinary whole numbers, and between $-1$ and $1$ there is only one of these
- Powers, digits and distances of a whole number can be read from the places where its companions lie
:::
