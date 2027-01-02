title: Three presses
question: What makes an extension symmetric?
design: symmetric-extension
needs: calculating with fractions; polynomials with fractions as coefficients and their roots; irreducible polynomials, and that two polynomials with a common root have a common factor if one of them is irreducible; the field that a number generates, and its degree; the third chapter needs cubic equations, the fifth remainders modulo a prime and finite fields; the readings of this design go further
colour: #0e6655
form: chapters

# Three presses
@ Which equation does a button solve?

A calculator has only one button. If the number $x$ is on the display, one press replaces it by
$$1 - \frac1x .$$
Begin with $2$. You get $\frac12$, then $-1$, then $2$ again. Begin with $5$. You get $\frac45$, then $-\frac14$, then $5$.

:::try why
Show that it is always so: after three presses every number is back, except for two numbers with which the button breaks. Which two are they? And does some real number stay as it is?
+++ A hint
Calculate with the letter $x$. After two presses there is a simple fraction.
+++ Ours
After one press the display shows $\frac{x - 1}x$. After two it shows $1 - \frac x{x - 1} = \frac1{1 - x}$. After three it shows $1 - (1 - x) = x$. The button breaks at $0$. And from $1$ one gets to $0$, so $1$ leads to a break as well.

If a number stays, then $x = 1 - \frac1x$, so $x^2 - x + 1 = 0$. This equation has no real solution. So every real number other than $0$ and $1$ belongs to a round of three different numbers.
:::

Let us write $x^\prime = 1 - \frac1x$ and $x^{\prime\prime} = \frac1{1 - x}$ for the two others. Three numbers in a round want to be the three roots of one equation. Which one?

:::try equation
Find the product $x\,x^\prime x^{\prime\prime}$. Let $s$ be the sum of the three numbers. What is the sum of their three products in pairs? Write down the equation of degree $3$ which they satisfy.
+++ A hint
From $x^\prime = 1 - \frac1x$ follows a formula for $x\,x^\prime$.
+++ Ours
It is $x \cdot \frac{x - 1}x \cdot \frac1{1 - x} = -1$. And $x\,x^\prime = x - 1$. In the same way $x^\prime x^{\prime\prime} = x^\prime - 1$ and $x^{\prime\prime}x = x^{\prime\prime} - 1$. So the sum of these products is $s - 3$. The equation is
$$t^3 - s\,t^2 + (s - 3)\,t + 1 = 0 .$$
:::

So all rounds of the button are described by one family of equations. It has a single number $s$ in it, which one may choose.

:::piece roots
:::

*Choose $s$ and press the button.* You see the three roots, and an arrow that shows where each of them goes.

:::try parts
Prove what the piece shows: whatever real number $s$ is, the equation has three real roots, one below $0$, one between $0$ and $1$, and one above $1$.
+++ A hint
What is the value of $t^3 - st^2 + (s - 3)t + 1$ at $0$ and at $1$?
+++ Ours
The values are $1$ and $1 - s + s - 3 + 1 = -1$, whatever $s$ is. So there is a root between $0$ and $1$. Far to the left the values are negative, so there is one below $0$. Far to the right they are positive, so there is one above $1$. A cubic equation has no more.

The button sends each part to another one. If $x$ lies between $0$ and $1$, then $1 - \frac1x$ is negative. If $x$ is negative, then $1 - \frac1x$ is above $1$. And from there one comes back between $0$ and $1$.
:::

Now choose a *whole* number for $s$. Then no root is a fraction.

:::try norational
Show this. Then conclude that the polynomial is irreducible over $\mathbb Q$.
+++ A hint
A fraction that solves an equation with whole coefficients and leading coefficient $1$ [is a whole number](A:nt.approx.rational-root), and it divides the last coefficient.
+++ Ours
A rational root would be $1$ or $-1$. At $1$ the value is $-1$. At $-1$ it is $-1 - s - s + 3 + 1 = 3 - 2s$, an odd number, so not $0$. A polynomial of degree $3$ that has a proper factor has one of degree $1$, and with it a rational root. So this one is irreducible.
:::

So the three roots are numbers such as $2.8793\ldots$, which no fraction describes. Yet if you know *one* of them exactly, you know all three. One press gives the next. That is unusual. Take the equation $t^3 = 2$. Its first root is the real number $\sqrt[3]2$. The two others are not real. No calculation with $\sqrt[3]2$ and fractions will ever lead to them, for it leads only to real numbers.

And there is more in it. Let $x$ be a root for a whole $s$. In the field $\mathbb Q(x)$ replace $x$ by $x^\prime$ everywhere. Every equation between its numbers that is true stays true, because $x$ and $x^\prime$ satisfy [the same irreducible equation](A:fld.embeddings.one-root). So the whole field can be turned by one press, and no rational equation notices it.

:::read R:dev.fld.symmetry.relations.which-permutations | Which permutations of the roots are symmetries?
The four roots of $X^4 = 2$ can be exchanged in $24$ ways, and only eight of them keep all equations. There the notion is built up slowly.
:::

:::answer 0
A first answer, however rough. **What makes an extension symmetric?** The field of a root of our equation can be turned into itself. The field of $\sqrt[3]2$ cannot. What does the one have that the other lacks?
:::

:::found
- The button $x \mapsto 1 - \frac1x$ brings every number back after three presses
- Its rounds are the roots of $t^3 - st^2 + (s - 3)t + 1$, and these are always real
- For a whole number $s$ the roots are irrational, and each can be calculated from each other one
:::

# Two, three, four, six
@ After how many presses can a button come home?

Let us build other buttons. We allow a fraction with four whole numbers in it,
$$x \mapsto \frac{ax + b}{cx + d}, \qquad ad - bc \neq 0 .$$
The condition is there because otherwise the result is the same for all $x$. Our button is $\frac{x - 1}x$, with the numbers $1, -1, 1, 0$.

:::piece press
:::

*Choose the four numbers.* The piece begins with one number and presses until it is back, at most sixty times. Most buttons never come home. Look for some that do. After how many presses? We look for the number of presses that works for *every* $x$.

:::try find
Find a button that needs exactly two presses, one that needs four, and one that needs six. Did you find one with five?
+++ A hint
For two presses there are very simple ones. For four try the numbers $1$ and $-1$ only.
+++ Ours
Two: $\frac1x$, or $1 - x$, or $-x$. Four: $\frac{1 + x}{1 - x}$, for it sends $x$ to $\frac{1 + x}{1 - x}$, $-\frac1x$, $\frac{x - 1}{x + 1}$ and back to $x$. Six: $\frac{x + 1}{2 - x}$, or $\frac{3x + 3}{3 - x}$. There is none with five, and none with seven or more. Two reasons for this follow, one that one can see and one that one can calculate.
:::

## A star of lines

Draw the number line. Above it, over the number $\frac12$, mark a point $P$ at the height $\frac{\sqrt3}2$. So $0$, $1$ and $P$ are the corners of a triangle with three equal sides. Lay a line through $P$. It meets the number line in some number. Turn it by $60$ degrees. Which number does it meet now?

:::piece star
:::

*Turn the star.* With three lines the numbers that it meets are always $x$, $1 - \frac1x$ and $\frac1{1 - x}$.

:::try startest
Check it first for the line through $P$ and $0$: what are the two other lines, and what does the button do with $0$? Then prove it for all $x$.
+++ A hint
If a line stands at the angle $\theta$ from the vertical, it meets the number $x = \frac12 + \frac{\sqrt3}2\tan\theta$. You need the formula $\tan(\theta + \varphi) = \frac{\tan\theta + \tan\varphi}{1 - \tan\theta\tan\varphi}$.
+++ Ours
The sides of the triangle make angles of $60$ degrees. So one of the other lines goes through $P$ and $1$, and the third is parallel to the number line. It meets no number, or "the number $\infty$". In this sense the button makes the round $0 \to \infty \to 1 \to 0$. That is its breaking.

Put $u = \tan\theta$, so $x = \frac{1 + \sqrt3u}2$. Turned by $60$ degrees, $u$ becomes $v = \frac{u + \sqrt3}{1 - \sqrt3u}$. Then
$$\frac{1 + \sqrt3v}2 = \frac{1 - \sqrt3u + \sqrt3u + 3}{2(1 - \sqrt3u)} = \frac2{1 - \sqrt3u} .$$
And $\sqrt3u = 2x - 1$, so this is $\frac2{2 - 2x} = \frac1{1 - x}$. That is two presses. So turning by $60$ degrees in the other direction is one press.
:::

After three turns by $60$ degrees each line lies on itself again, and that is the whole secret of the button. For the star with four lines $P$ stands at the height $1$ over the number $0$, and for the one with six at the height $\sqrt3$. Everybody could draw a star with *five* lines as well, with $36$ degrees between neighbours. Its button exists too. But there is an irrational number in it, wherever $P$ stands.

:::law Two, three, four and six
Let $a, b, c, d$ be fractions with $ad - bc \ne 0$. If the button $x \mapsto \frac{ax + b}{cx + d}$ comes home after $n$ presses for every $x$, and not before, then $n$ is $1$, $2$, $3$, $4$ or $6$.
:::

:::try only
Prove it. Write the button as a table $M$ with the rows $a, b$ and $c, d$. Pressing twice means multiplying the table by itself. Put $\tau = a + d$ and $\Delta = ad - bc$.
+++ A hint
It is $M^2 = \tau M - \Delta I$, where $I$ is the table of the button that does nothing. So each power $M^n$ has the form $u_nM - \Delta u_{n-1}I$. Find the rule for the numbers $u_n$.
+++ Another hint
Put $r = \frac{\tau^2}\Delta$. Show that the button comes home after $n \ge 2$ presses only if $r$ satisfies an equation with whole coefficients and leading coefficient $1$. How large can $r$ be?
+++ Ours
Multiply $M^n = u_nM - \Delta u_{n-1}I$ by $M$. This gives $u_{n+1} = \tau u_n - \Delta u_{n-1}$, with $u_0 = 0$ and $u_1 = 1$. So
$$u_2 = \tau, \quad u_3 = \tau^2 - \Delta, \quad u_4 = \tau(\tau^2 - 2\Delta), \quad u_5 = \tau^4 - 3\tau^2\Delta + \Delta^2, \quad u_6 = \tau(\tau^2 - \Delta)(\tau^2 - 3\Delta).$$
Two tables belong to the same button exactly if one is a multiple of the other. Let the button not be $x \mapsto x$. Then $M$ is not a multiple of $I$, and so $M^n$ is one exactly if $u_n = 0$.

Each $u_n$ is a power of $\Delta$, perhaps times $\tau$, times a polynomial in $r$ with whole coefficients and leading coefficient $1$. One sees it from the rule. If $\tau = 0$, then $n = 2$. Otherwise $r$ is a root of such a polynomial, and as a rational number it is whole.

Here we have used that [a rational root](A:nt.approx.rational-root) of such a polynomial is whole.

On the other hand let $\lambda$ and $\mu$ be the two complex numbers with the sum $\tau$ and the product $\Delta$. By the same rule $u_n$ is $\lambda^{n-1} + \lambda^{n-2}\mu + \dots + \mu^{n-1}$. If it is $0$, then $\lambda \neq \mu$ and $\lambda^n = \mu^n$. So $\frac\lambda\mu$ is a number $w \neq 1$ on the unit circle, and $r = \frac{(\lambda + \mu)^2}{\lambda\mu} = w + 2 + \frac1w$ is a real number with $0 \le r < 4$. So $r$ is $0$, $1$, $2$ or $3$. Then $u_2$, $u_3$, $u_4$ or $u_6$ is $0$.

For five presses one would need $r^2 - 3r + 1 = 0$, and $r = \frac{3 \pm \sqrt5}2$ is not a fraction.
:::

So the whole secret is one number, $\frac{(a + d)^2}{ad - bc}$. If a button comes home, this number is whole and lies between $0$ and $4$. That leaves four values, and each belongs to one number of presses.

:::try equal
Here is a puzzle that looks quite different. Find three *different* numbers $x, y, z$ with
$$x + \frac1y = y + \frac1z = z + \frac1x .$$
Which values can the common sum have?
+++ A hint
Call the common value $k$. Then $y = \frac1{k - x}$, and $z$ comes from $y$ in the same way.
+++ Another hint
Three presses of the button $x \mapsto \frac1{k - x}$ bring this $x$ back. Is that enough to say that they bring *every* number back?
+++ Ours
The button has the table with the rows $0, 1$ and $-1, k$, so $\tau = k$ and $\Delta = 1$. Three presses have the table $u_3M - u_2I$. If $u_3 \ne 0$, a number that comes back after three presses satisfies $\frac{-u_2x + u_3}{-u_3x + ku_3 - u_2} = x$. That is $u_3(x^2 - kx + 1) = 0$, and so $x = \frac1{k - x} = y$. But the three numbers are to be different. So $u_3 = k^2 - 1 = 0$, and $k = 1$ or $k = -1$.

Both occur. For $k = 1$ it is the button $\frac1{1 - x}$, so $2$, $-1$, $\frac12$ is a solution: $2 - 1 = -1 + 2 = \frac12 + \frac12$. With the opposite signs one gets one for $k = -1$.
:::

:::found
- Buttons with fractions in them come home after two, three, four or six presses, or never
- Our button is a star of three lines that turns by $60$ degrees, seen on a line
- Three different numbers with $x + \frac1y = y + \frac1z = z + \frac1x$ exist only for the common value $1$ or $-1$
:::

# One button for all
@ Which cubic equations have a button?

The equation $a^3 - 3a + 1 = 0$ has three real roots. If $a$ is one of them, then $a^2 - 2$ is another one. That is a button too, and it does not look like ours. Is there a whole zoo of buttons for cubic equations?

:::try another
Check that $a^2 - 2$ satisfies the equation if $a$ does.
+++ Ours
Put $b = a^2 - 2$. Then $b^3 - 3b + 1 = a^6 - 6a^4 + 9a^2 - 1 = (a^3 - 3a)^2 - 1 = (-1)^2 - 1 = 0$.
:::

Let $f$ be an irreducible polynomial of degree $3$ with fractions as coefficients. We say that $f$ *has a button* if its three roots $a$, $a^\prime$, $a^{\prime\prime}$ lie in the field $\mathbb Q(a)$. Then there is a symmetry of this field that sends $a$ to $a^\prime$. It cannot exchange $a$ with $a^\prime$ and keep $a^{\prime\prime}$: whoever keeps one root keeps all that can be calculated from it, and that is everything. So it moves the roots in a round, $a \to a^\prime \to a^{\prime\prime} \to a$. For every number $z$ in the field we write $z^\prime$ for what becomes of it.

:::law One button for all
Let $f$ be an irreducible polynomial of degree $3$ with rational coefficients that has a button. Then there is a number $z$ with $\mathbb Q(z) = \mathbb Q(a)$ for which the button is
$$z^\prime = 1 - \frac1z .$$
So $z$ is a root of $t^3 - st^2 + (s - 3)t + 1$ for some fraction $s$.
:::

The zoo has only one animal. To find $z$ we need nothing but three numbers whose sum is $0$.

:::try zero
Let $w \neq 0$ be a number of the field with $w + w^\prime + w^{\prime\prime} = 0$. Put $z = -\frac{w^\prime}w$ and calculate $z^\prime$.
+++ A hint
If $w$ goes to $w^\prime$, where does $w^\prime$ go?
+++ Ours
It is
$$z^\prime = -\frac{w^{\prime\prime}}{w^\prime} = \frac{w + w^\prime}{w^\prime} = 1 + \frac w{w^\prime} = 1 - \frac1z .$$
:::

:::try finish
Finish the proof. How does one find such a $w$, and why does $z$ generate the whole field?
+++ A hint
Move the roots of $f$ so that their sum becomes $0$.
+++ Another hint
What would happen if $z$ were a fraction? Which degrees can a field between $\mathbb Q$ and $\mathbb Q(a)$ have?
+++ Ours
Let $m$ be a third of the sum $a + a^\prime + a^{\prime\prime}$. It is a fraction, because the sum is a coefficient of $f$, up to its sign. Put $w = a - m$. It is not $0$, since $a$ is not a fraction, and the three numbers $w, w^\prime, w^{\prime\prime}$ have the sum $0$.

If $z$ were a fraction, the symmetry would not move it, and $z = 1 - \frac1z$. But no real number does this. So $\mathbb Q(z)$ is larger than $\mathbb Q$. Its degree divides $3$, and so it is all of $\mathbb Q(a)$. The sum $s = z + z^\prime + z^{\prime\prime}$ stays the same under the symmetry. So does every number that the symmetry does not move, and such a number is a fraction: a number of degree $3$ goes to a *different* root of its equation, since otherwise the symmetry would keep the whole field. So $s$ is a fraction, and $z$ is a root of the equation that we know.
:::

For $a^3 - 3a + 1 = 0$ the sum of the roots is $0$ already. So $z = -\frac{a^2 - 2}a = \frac2a - a$. And from $\frac1a = 3 - a^2$ one gets $z = 6 - a - 2a^2$.

:::try whichs
Take the root $a = 0.3473$ and calculate $z$. Then find $s$.
+++ Ours
$z = 2 \cdot 2.8794 - 0.3473 = 5.4115$. The next numbers are $1 - \frac1z = 0.8152$ and then $1 - \frac1{0.8152} = -0.2267$. The sum is $6.000$. And it is exactly $6$: one has to add $6 - a - 2a^2$ over the three roots. The sum of the roots is $0$, and the sum of their squares is $0^2 - 2 \cdot (-3) = 6$. So $s = 18 - 0 - 12 = 6$.
:::

But for $s = 0$ our equation *is* $t^3 - 3t + 1$. So $s = 0$ and $s = 6$ give the same field. Another $w$ with the sum $0$ can give another $s$. So a field may have several names in the family. But no field with a button is without a name.

## How does one see it in the equation?

Every cubic equation can be brought into the form $x^3 + px + q = 0$ by moving the roots. Which $p$ and $q$ have a button?

:::try square
Let $a, b, c$ be the roots of the irreducible polynomial $x^3 + px + q$, and let $\delta = (a - b)(b - c)(c - a)$. Show that
$$(a - b)(a - c) = 3a^2 + p, \qquad b, c = \frac12\left(-a \pm \frac\delta{3a^2 + p}\right) .$$
Conclude that there is a button exactly if $\delta$ is a fraction.
+++ A hint
$x^3 + px + q = (x - a)(x^2 + ax + a^2 + p)$. Put $x = a$ into the second factor.
+++ Another hint
If there is a button, what does it do with $\delta$?
+++ Ours
Dividing by $x - a$ gives the quadratic factor $(x - b)(x - c) = x^2 + ax + a^2 + p$. At $x = a$ its value is $3a^2 + p$. It is not $0$, for an irreducible cubic polynomial over $\mathbb Q$ has no multiple root. So $\delta = -(b - c)(3a^2 + p)$. Now $b + c = -a$, and $b - c$ is $\frac\delta{3a^2 + p}$ up to the sign. This gives $b$ and $c$.

If $\delta$ is a fraction, then $b$ and $c$ are in $\mathbb Q(a)$, and there is a button. Conversely, let there be a button. It sends $a \to b \to c \to a$ or the other way round. So it only exchanges the factors of $\delta$ in a round, and $\delta$ stays the same. So it is a fraction.
:::

One can see $\delta$ without knowing the roots, for $\delta^2 = -4p^3 - 27q^2$, [as one finds by multiplying out](A:fld.galois.cubic). So the question is only whether $-4p^3 - 27q^2$ is the square of a fraction. For $x^3 - 3x + 1$ it is $108 - 27 = 81 = 9^2$. For $x^3 - 2$ it is $-108$.

:::answer 1
You have seen one family that contains every cubic equation with a button. **What makes an extension symmetric?** Is it a matter of the number $a$ that one has chosen, or of the field?
:::

:::found
- From three numbers with the sum $0$ one gets the button $1 - \frac1z$, by dividing neighbours
- So every cubic field with a button belongs to the one family
- There is a button exactly if $-4p^3 - 27q^2$ is the square of a fraction, and then there is a formula for the other roots
:::

# What the button leaves alone
@ Which expressions do not notice a press?

I think of a number $x$. I do not tell you which one, but I tell you the sum
$$s = x + \left(1 - \frac1x\right) + \frac1{1 - x} .$$
Then you know $x$, except that you cannot tell it from the two others of its round. The sum does not notice the button. Which other expressions have this property? For example $x^2 + (1 - \frac1x)^2 + \frac1{(1 - x)^2}$, or one that looks much wilder. Do they tell you anything that $s$ does not?

:::try wild
The expression $\frac{(x^2 - x + 1)^3}{x^2(x - 1)^2}$ does not notice the button. Show this, and write it by means of $s$ alone.
+++ A hint
What does $x^2 - x + 1$ become if one puts in $1 - \frac1x$?
+++ Another hint
Divide: $s = \frac{x^3 - 3x + 1}{x(x - 1)}$. Try $x = 2$ and $x = 3$, and guess a quadratic expression in $s$.
+++ Ours
With $x^\prime = \frac{x - 1}x$ one gets $x^{\prime2} - x^\prime + 1 = \frac{(x-1)^2 - x(x - 1) + x^2}{x^2} = \frac{x^2 - x + 1}{x^2}$, and $x^\prime(x^\prime - 1) = -\frac{x - 1}{x^2}$. So the expression becomes $\frac{(x^2 - x + 1)^3}{x^6} \cdot \frac{x^4}{(x - 1)^2}$, and this is what it was.

It is $s^2 - 3s + 9$. To check it, multiply $(x^3 - 3x + 1)^2 - 3(x^3 - 3x + 1)x(x - 1) + 9x^2(x - 1)^2$ out. This is $x^6 - 3x^5 + 6x^4 - 7x^3 + 6x^2 - 3x + 1$, and so is $(x^2 - x + 1)^3$.
:::

It is no accident that this was possible. Here it is good to forget which number $x$ is, and to calculate with the letter. All fractions of polynomials in the letter $x$ with rational coefficients form a field, $\mathbb Q(x)$. The button turns this field into itself: it puts $1 - \frac1x$ for $x$ everywhere. And what it leaves alone is a smaller field.

:::law As many symmetries as the degree
Let $L = K(x)$ be a field that is generated by $x$ over a field $K$, and let $G$ be a group of $n$ symmetries of $L$ that leave all elements of $K$ alone. Let $F$ be the field of all elements of $L$ that every symmetry in $G$ leaves alone. Then $L$ has the degree $n$ over $F$.
:::

:::try degree
Prove it.
+++ A hint
Let $x_1, \dots, x_n$ be the images of $x$ under the $n$ symmetries. Why are they different? What do the symmetries do with the polynomial $(t - x_1)(t - x_2) \cdots (t - x_n)$?
+++ Another hint
If a polynomial with coefficients in $F$ has the root $x$, which other roots does it have?
+++ Ours
A symmetry that leaves $K$ alone is known if one knows the image of $x$, since everything in $L$ is calculated from $x$ and $K$. So different symmetries give different images, and $x_1, \dots, x_n$ are different. Every symmetry in $G$ only exchanges them. So the coefficients of $(t - x_1) \cdots (t - x_n)$ do not change, and they lie in $F$. So $x$ has a degree of at most $n$ over $F$.

On the other hand let $h$ be a polynomial over $F$ with $h(x) = 0$. Apply a symmetry. The coefficients stay, and $x$ goes to $x_i$. So $h(x_i) = 0$ for all $i$, and if $h \neq 0$, its degree is at least $n$. So $x$ has exactly the degree $n$ over $F$. And $F(x)$ contains $K$ and $x$, so it is $L$.
:::

The images of $x$ under the symmetries are exactly the roots of its equation over $F$. That is the whole reason: to count symmetries is to count roots.

:::try onlys
Conclude: every expression that does not notice the button $1 - \frac1x$ is a fraction of polynomials in $s$.
+++ A hint
Which degree has $x$ over the field $\mathbb Q(s)$? And this field lies in $F$.
+++ Ours
The letter $x$ satisfies $t^3 - st^2 + (s - 3)t + 1 = 0$. So $\mathbb Q(x)$ has at most the degree $3$ over $\mathbb Q(s)$. But $\mathbb Q(s)$ lies in $F$, and over $F$ the degree is $3$ already. Since [degrees multiply](A:fld.extensions.product-basis), $F$ has the degree $1$ over $\mathbb Q(s)$. So $F = \mathbb Q(s)$.
:::

The proof does not calculate anything. It compares two degrees, and there is no room between them. So whoever shows you a complicated expression that does not notice the button has shown you a formula in $s$, and need not even say which.

## Two buttons

Now let the calculator have a second button, $x \mapsto 1 - x$. How many numbers can one reach with both?

:::piece six
:::

The line of numbers is bent into a circle here. Lay the star from before over it: a line through $P$ meets the number line in one point, and it meets a circle through $P$ in one further point. So each number has its place on the circle, and $\infty$ has one too, at the top. *Move $x$.* One button turns the triangle by a third. The other is a mirror.

:::try sixnumbers
Show that in general one reaches six numbers, $x$, $1 - \frac1x$, $\frac1{1 - x}$ and $1 - x$, $\frac1x$, $\frac x{x - 1}$. For which real numbers are there fewer?
+++ Ours
The first three are a round of the button $1 - \frac1x$. The second button sends them to $1 - x$, $\frac1x$ and $\frac x{x - 1}$, in this order. And the first button makes a round of these three too: $1 - x \to 1 - \frac1{1 - x} = \frac x{x - 1} \to 1 - \frac{x - 1}x = \frac1x \to 1 - x$. So no further numbers come.

There are fewer if $x$ equals one of the last three. From $x = 1 - x$ follows $x = \frac12$. From $x = \frac1x$ follows $x = -1$, as $1$ is not allowed. From $x = \frac x{x - 1}$ follows $x = 2$, as $0$ is not allowed. On the circle these are the three places opposite to $0$, $1$ and $\infty$. They form one round.
:::

:::try guess
I think of a number, and I tell you that $\frac{(x^2 - x + 1)^3}{x^2(x - 1)^2} = \frac{343}{36}$. This is an equation of degree six. Find all its solutions.
+++ A hint
This expression does not notice the second button either. Why? So one solution is enough.
+++ Ours
In the second button $x$ becomes $1 - x$. So $x(x - 1)$ stays the same, and so does $x^2 - x + 1 = x(x - 1) + 1$. The expression does not notice the two buttons.

With $343 = 7^3$ and $36 = 6^2$ one guesses $x^2 - x + 1 = 7$ and $x(x - 1) = 6$. That is $x = 3$. So the solutions are $3, \frac23, -\frac12$ and $-2, \frac13, \frac32$. These are six, and an equation of degree six has no more.
:::

These six numbers are old friends of everybody who looks at photographs. If four points $A, B, C, D$ lie on a line in space and one takes a picture, all distances change, and so do their ratios. But the number
$$x = \frac{AC \cdot BD}{BC \cdot AD}$$
is the same on the picture as on the line, if the distances have signs. It is [the cross-ratio](A:geo.infinity.cross-ratio). Now somebody gives names to the four points in another order.

:::try names
There are $24$ orders. How many different numbers does one get in this way? Which exchange of two names is the button $1 - x$, and which is $\frac1x$?
+++ A hint
Take for example the places $A = 0$, $B = 1$, $C = 3$, $D = -2$.
+++ Another hint
What happens if one exchanges $A$ with $B$ and at the same time $C$ with $D$?
+++ Ours
Let the letters be the places on the line, so that $x = \frac{(C - A)(D - B)}{(C - B)(D - A)}$. If one exchanges $A$ with $B$, one gets $\frac1x$. The same happens if one exchanges $C$ with $D$. So both exchanges together change nothing. Also if one exchanges $A$ with $C$ and $B$ with $D$, nothing changes. So each value belongs to at least four orders, and there are at most six values.

Exchange $B$ with $C$. Then one gets $y = \frac{(B - A)(D - C)}{(B - C)(D - A)}$. And $x + y = 1$, because
$$(C - A)(D - B) - (B - A)(D - C) = (C - B)(D - A) ,$$
as one sees by multiplying out. So this exchange is the button $1 - x$. With the two buttons one reaches all six numbers. For $A = 0$, $B = 1$, $C = 3$, $D = -2$ they are $\frac94, \frac59, -\frac45$ and $-\frac54, \frac49, \frac95$.
:::

So whoever wants a number that belongs to four points and not to their names has to take an expression that does not notice the two buttons. By the law there is only one of them, up to calculating with it further: $s^2 - 3s + 9$. For the second button sends $s$ to $3 - s$, and the degree of $\mathbb Q(x)$ over the field of the expressions without names is six.

:::found
- If a group of $n$ symmetries acts on a field with one generator, the field has the degree $n$ over what stays
- What does not notice the button is a formula in $s$, and one need not search for it
- Four points on a line have six numbers, and one number $s^2 - 3s + 9$ that does not depend on their names
:::

# Primes that never come
@ Which primes divide the values of our polynomial?

Take $s = 1$ and put whole numbers into $T(n) = n^3 - n^2 - 2n + 1$. The values for $n = 3, 4, 5, 6, 7$ are
$$13, \quad 41, \quad 91 = 7 \cdot 13, \quad 169 = 13 \cdot 13, \quad 281 .$$
And on the other side, for $n = -2, -3, -4, -5, -6$, they are $-7, -29, -71, -139, -239$. No value is even. None is a multiple of $3$, $5$ or $11$. One can go on for a long time. Some primes come again and again, and others never do.

:::piece primes
:::

*Choose the polynomial, and change the width of the table.* A prime is filled if it divides some value, and it has a thick border if it divides $s^2 - 3s + 9$. Is there a width at which order comes into it?

:::try zeroorthree
First a smaller observation. Let $p$ be a prime that does not divide $s^2 - 3s + 9$, where $s$ is a whole number. Show that among the remainders modulo $p$ either *none* or *exactly three* make $n^3 - sn^2 + (s - 3)n + 1$ a multiple of $p$.
+++ A hint
The button needs only a division. Can one press it with remainders?
+++ Another hint
When does a remainder stay as it is?
+++ Ours
Let $n$ be such a remainder. It is not $0$ and not $1$, for the values there are $1$ and $-1$. So one can press the button modulo $p$. The three numbers $n$, $n^\prime = 1 - \frac1n$ and $n^{\prime\prime} = \frac1{1 - n}$ have the product $-1$, and if $s_1$ is their sum, they are the roots of $t^3 - s_1t^2 + (s_1 - 3)t + 1$. Put in $t = n$ and subtract the polynomial with $s$. This gives $(s - s_1)(n^2 - n) = 0$. So $s_1 = s$, and $n^\prime$ and $n^{\prime\prime}$ are roots as well.

If two of the three were equal, then $n = n^\prime$, since pressing goes round. So $n^2 - n + 1 = 0$ and $s = 3n$. Then $s^2 - 3s + 9 = 9(n^2 - n + 1) = 0$ modulo $p$, and this was excluded.
:::

So one solution gives three, as with the real roots. But what decides whether there is one? If you have tried the width $7$ for $s = 1$, you have seen it.

:::law Who divides the values?
A prime $p$ divides some value of $n^3 - n^2 - 2n + 1$, with a whole number $n$, if and only if $p = 7$ or $p$ has the remainder $1$ or $6$ modulo $7$.
:::

Why seven? There is no seven in the polynomial. It is hidden in the roots. Put $t = -\left(u + \frac1u\right)$. Then
$$t^3 - t^2 - 2t + 1 = -\left(u^3 + u^2 + u + 1 + \frac1u + \frac1{u^2} + \frac1{u^3}\right) .$$
And the bracket is $0$ exactly if $u^7 = 1$, except for $u = 1$, where it is $7$.

:::try seven
Check the formula, and prove the law.
+++ A hint
Let $n$ be a solution modulo $p$. The equation $u^2 + nu + 1 = 0$ has a solution $u$ in some larger field. What is $u^7$?
+++ Another hint
In a field that contains the remainders modulo $p$, the map $u \mapsto u^p$ carries a solution of $u^2 + nu + 1 = 0$ to a solution. The two solutions are $u$ and $\frac1u$.
+++ Ours
Let $y = u + \frac1u$. Then $u^2 + \frac1{u^2} = y^2 - 2$ and $u^3 + \frac1{u^3} = y^3 - 3y$. So the bracket is $y^3 + y^2 - 2y - 1$. With $t = -y$ the polynomial is $-y^3 - y^2 + 2y + 1$.

*If $p$ divides a value.* Let $n$ be the remainder and $u$ a solution of $u^2 + nu + 1 = 0$ in [a larger field](A:ring.splitting.family), if there is none among the remainders. Then $n = -(u + \frac1u)$, and the bracket is $0$. Multiply it by $u^3(u - 1)$. This gives $u^7 = 1$. If $u = 1$, the bracket is $7$, so $p = 7$. Otherwise $7$ is the smallest exponent with $u^7 = 1$. Now $u^p$ satisfies the same quadratic equation as $u$, for taking the $p$th power [respects sums and products](A:ring.characteristic.additive-power) and leaves the remainder $n$ alone. So $u^p = u$ or $u^p = \frac1u$, that is, $u^{p-1} = 1$ or $u^{p+1} = 1$. So $7$ divides $p - 1$ or $p + 1$.

*Conversely.* For $p = 7$ the value at $5$ is $91$. Let $7$ divide $p - 1$ or $p + 1$. In some larger field the polynomial $x^7 - 1$ has all its roots. They are not all equal to $1$: otherwise $x^7 - 1 = (x - 1)^7$, and the coefficient $-7$ of $x^6$ would be $0$, but $p$ is not $7$. So there is a $u \ne 1$ with $u^7 = 1$. Put $n = -(u + \frac1u)$. Then $n^p = -(u^p + u^{-p}) = n$, because $u^p$ is $u$ or $\frac1u$. The elements with $n^p = n$ are the $p$ remainders, for the equation has no more than $p$ solutions. So $n$ is a remainder, and the bracket is $0$, since multiplied by $u - 1 \neq 0$ it gives $u^{-3}(u^7 - 1) = 0$.
:::

So *the button is the reason for three solutions, and a seventh part of a circle is the reason for the remainders*. The three real roots are $-2\cos\frac{360^\circ}7$, $-2\cos\frac{720^\circ}7$ and $-2\cos\frac{1080^\circ}7$.

:::try infinite
Show that there are infinitely many primes that have the remainder $1$ or $6$ modulo $7$.
+++ A hint
Follow Euclid. If $p_1, \dots, p_k$ are such primes, put a suitable number into the polynomial.
+++ Ours
Let $N = 7p_1 \cdots p_k$, where there may be no $p_i$ at all. The value $T(N) = N^3 - N^2 - 2N + 1$ has the remainder $1$ modulo $7$ and modulo each $p_i$. It is larger than $1$, since $N \ge 7$. So it has a prime factor. This is neither $7$ nor one of the $p_i$, and by the law it has the remainder $1$ or $6$.
:::

:::try thirteen
For $s = -1$ the polynomial is $n^3 + n^2 - 4n + 1$. Find the width at which the filled primes stand in columns, and state the rule. Which four columns are they, and what do they have to do with each other?
+++ A hint
$s^2 - 3s + 9 = 13$.
+++ Another hint
Look at the powers of $5$ modulo $13$.
+++ Ours
At the width $13$ the filled primes stand in the columns $1, 5, 8, 12$, and $13$ itself is filled. These are the powers of $5$: $5, 25 = 12, 60 = 8, 40 = 1$. They are also the cubes: $1$, $8$, $27 = 1$, $64 = 12$, $125 = 8$, $216 = 8$, and so on. Here the roots are sums of *four* numbers on the circle, $u + u^5 + u^8 + u^{12}$ with $u^{13} = 1$ and $u \ne 1$. Taking the $p$th power leaves the sum alone if $p$ is one of the four remainders. If not, it moves the sum to another one of the three. For $p \neq 13$ these are different, since the product of their differences is $13$ or $-13$. So then the sum is no remainder modulo $p$.
:::

:::answer 2
You have pressed the same button with real numbers, with letters and with remainders. **What makes an extension symmetric?** What did all three have in common?
:::

:::found
- Modulo a prime that does not divide $s^2 - 3s + 9$ the polynomial has no root or three
- For $s = 1$ the primes that come are $7$ and those with the remainder $1$ or $6$ modulo $7$
- The polynomial gives a proof like Euclid's for infinitely many of them
:::

# A button made of squares
@ Can one do it without dividing?

On an old calculator dividing is slow. Is there a button that only squares a number and adds a constant, $x \mapsto x^2 + c$, and that has a round of three? We have met one, with $c = -2$: it moves the roots of $a^3 - 3a + 1$.

It cannot bring *every* number back. If one squares large numbers, they only become larger. But it may have some rounds of three numbers.

:::try every
Let $f$ be an irreducible polynomial of degree $3$ with rational coefficients that has a button. Show that in the field $\mathbb Q(a)$ of its root there is a number $x$ that generates the field and whose button is $x^\prime = x^2 + c$, with a fraction $c$.
+++ A hint
The number $a^\prime$ lies in $\mathbb Q(a)$. So $a^\prime = ua^2 + va + w$ with fractions $u, v, w$.
+++ Another hint
Show that $u \ne 0$. Then complete the square.
+++ Ours
Every number of $\mathbb Q(a)$ has the form $ua^2 + va + w$. Suppose $u = 0$. Then $a^\prime = va + w$, and the sum of three such steps must bring $a$ back. So $v^3 = 1$, hence $v = 1$, and then $3w = 0$. So $a^\prime = a$, which is false.

Put $x = ua + \frac v2$. Then
$$x^\prime = ua^\prime + \frac v2 = u^2a^2 + uva + uw + \frac v2 = x^2 - \frac{v^2}4 + uw + \frac v2 .$$
So $c = uw + \frac v2 - \frac{v^2}4$. And $a$ can be calculated from $x$.
:::

So every cubic equation with a button has a button made of squares. Which constants $c$ occur?

:::piece square
:::

*Move $t$.* The curve is $y = x^2 + c$. Go from a number on the slanted line up or down to the curve, then sideways to the slanted line, and so on. The path closes after three steps.

:::try findc
Let $a \to b \to d \to a$ be a round of three different numbers under $x^2 + c$, and let $t = a + b + d$. Show that $(a + b)(b + d)(d + a) = 1$. Then show that the three numbers are the roots of
$$f(x) = x^3 - t\,x^2 + e\,x - (te - 1), \qquad e = ab + bd + da .$$
+++ A hint
Subtract: $b = a^2 + c$ and $d = b^2 + c$.
+++ Another hint
$a + b = t - d$.
+++ Ours
It is $d - b = b^2 - a^2 = (b - a)(b + a)$. In the same way $a - d = (d - b)(d + b)$ and $b - a = (a - d)(a + d)$. Multiply the three equations. The differences are not $0$ and cancel, and the product of the sums is $1$.

The sums are $t - d$, $t - a$ and $t - b$. So their product is $f(t)$, where $f$ is the polynomial with the three roots, $f(x) = x^3 - tx^2 + ex - abd$. So $1 = f(t) = te - abd$, and $abd = te - 1$.
:::

Adding the three equations $b = a^2 + c$ and so on gives $t = t^2 - 2e + 3c$. Multiply them by $a$, $b$ and $d$ before adding, and you get $e = (a^3 + b^3 + d^3) + ct$. The sum of the cubes is $t^3 - 3te + 3abd = t^3 - 3$. If one puts the first into the second, then $(3 - 2t)(c + t^2 + t + 2) = 0$ remains. So for $t \neq \frac32$ everything hangs on the sum $t$ alone.

:::law Squares in a round
Let $t$ be a fraction, and put $c = -(t^2 + t + 2)$ and
$$f(x) = x^3 - t\,x^2 - (t^2 + 2t + 3)\,x + (t^3 + 2t^2 + 3t + 1) .$$
Then $f(x^2 + c) = -f(x)\,f(-x)$. If $a$ is a root of $f$, so is $a^2 + c$. If $f$ is irreducible, $x \mapsto x^2 + c$ moves its roots in a round of three.
:::

:::try check
Prove it, without multiplying out polynomials of degree six by hand if you can avoid it.
+++ A hint
The two sides are polynomials of degree $6$ in which only even powers of $x$ occur. Write $f(x) = xA + B$, where $A$ and $B$ contain only even powers.
+++ Ours
Let $y = x^2$, $A = y - (t^2 + 2t + 3)$ and $B = -ty + (t^3 + 2t^2 + 3t + 1)$. Then $f(x) = xA + B$ and $f(-x) = -xA + B$, so $-f(x)f(-x) = yA^2 - B^2$. This is a polynomial of degree $3$ in $y$, and so is $f(y + c)$. Put $m = t^2 + 2t + 3$, so $B = -ty + tm + 1$ and $c = t + 1 - m$.

On the left: $yA^2 - B^2 = y(y - m)^2 - (t(y - m) - 1)^2$. Put $v = y - m$. This is $(v + m)v^2 - (tv - 1)^2 = v^3 + (m - t^2)v^2 + 2tv - 1 = v^3 + (2t + 3)v^2 + 2tv - 1$.

On the right: $y + c = v + t + 1$, and $f(x) = x^3 - tx^2 - mx + tm + 1 = (x - t)(x^2 - m) + 1$. At $x = v + t + 1$ it is $(v + 1)\left((v + t + 1)^2 - m\right) + 1 = (v + 1)\left(v^2 + 2(t + 1)v - 2\right) + 1 = v^3 + (2t + 3)v^2 + 2tv - 1$. The two sides are the same.

So if $f(a) = 0$, then $f(a^2 + c) = 0$. Let $f$ be irreducible. If $a^2 + c = a$, then $a$ would have at most the degree $2$. So each root goes to another one. If two roots were exchanged, $a$ would satisfy $a = (a^2 + c)^2 + c$. This means $(a^2 - a + c)(a^2 + a + c + 1) = 0$, and the degree would again be at most $2$. So the roots go round.
:::

For $t = 0$ one gets $c = -2$ and $x^3 - 3x + 1$. For $t = 1$ it is $c = -4$ and $x^3 - x^2 - 6x + 7$. 

## With more numbers in the round

For five numbers in a round one can ask the same. Let $x$ have the degree $5$ over $\mathbb Q$. Can $x \mapsto x^2 + c$ with a fraction $c$ move the five roots of its equation in a round?

:::try eleven
Find one example. Use that $2\cos2\varphi = (2\cos\varphi)^2 - 2$, and that $2\cos\frac{360^\circ}{11}$ has the degree $5$.
+++ Ours
Take $c = -2$ and $x = 2\cos\frac{360^\circ}{11}$. Squaring and subtracting $2$ doubles the angle. The multiples of $\frac{360^\circ}{11}$ become $1, 2, 4, 8, 16, 32$. Now $16 = 5$ and $32 = 10$ modulo $11$, and $10$ has the same cosine as $1$. So there are five different numbers in the round: $1, 2, 4, 8, 5$. They are roots of one irreducible equation of degree $5$. Put $y = u + \frac1u$ with $u^{11} = 1$ and $u \neq 1$. Then $1 + y_1 + \dots + y_5 = 0$, where $y_k = u^k + u^{-k}$ is a polynomial in $y$ of degree $k$ with whole coefficients. So all five numbers satisfy one equation of degree $5$, and as $2\cos\frac{360^\circ}{11}$ has the degree $5$, this equation is irreducible.
:::

With three numbers every fraction $t$ gave a constant. With five numbers this is over. There are exactly *three* constants: $-2$, $-\frac{16}9$ and $-\frac{64}9$. Victor Flynn, Bjorn Poonen and Edward Schaefer [proved this](https://people.maths.ox.ac.uk/flynn/arts/art11.pdf) in 1996. The constants belong to points with rational coordinates on a curve, and that curve has only few of them.

:::found
- Every cubic equation with a button has one that only squares and adds a constant
- Each fraction $t$ gives such a constant, $-(t^2 + t + 2)$, and three numbers with the sum $t$
- For rounds of five numbers only three constants are left
:::

# No button
@ What is missing if a field cannot be turned?

Most equations have no button. We let a program look at all $x^3 + px + q$ with whole numbers $p$ and $q$ from $-100$ to $100$. Of these $39{,}116$ are irreducible, and only $66$ have a button. Among those up to $300$ it is $180$ of $356{,}636$.

Why is it so rare? A button makes the symmetries as many as they can possibly be.

:::law At most the degree
Let $L = K(a)$ have the degree $n$ over $K$. Then there are at most $n$ symmetries of $L$ that leave $K$ alone. There are $n$ of them exactly if the irreducible equation of $a$ over $K$ has $n$ different roots and all of them lie in $L$.
:::

:::try atmost
Prove it.
+++ A hint
Where can $a$ go? And if $b$ is a root in $L$, why is there a symmetry that sends $a$ to $b$?
+++ Ours
A symmetry sends $a$ to a root of its irreducible equation $f$ that lies in $L$, and it is known if one knows this root. So there are at most as many symmetries as different roots of $f$ in $L$, and these are at most $n$.

Conversely let $b$ be a root of $f$ in $L$. Put $b$ for $a$ in all expressions $c_0 + c_1a + \dots + c_{n-1}a^{n-1}$. This respects sums and products, because what matters for a product is only the equation $f(a) = 0$, and $f(b) = 0$ holds too. It loses nothing, for a map between fields that respects sums and products and sends $1$ to $1$ sends only $0$ to $0$. And a linear map from a space of finite dimension to itself that loses nothing reaches everything. So each root in $L$ gives a symmetry.
:::

So there are two ways in which symmetry can be lost. *Roots may lie elsewhere*, or *roots may coincide*.

## Roots that lie elsewhere

The field $\mathbb Q(\sqrt[3]2)$ has the degree $3$ and only the symmetry that does nothing. It can be repaired by adding what is missing. Let $\omega = -\frac12 + \frac{\sqrt3}2i$. The roots of $x^3 = 2$ are $\sqrt[3]2$, $\omega\sqrt[3]2$ and $\omega^2\sqrt[3]2$.

:::try repaired
What does the equation $x^3 = 2$ look like if one may use $\omega$ in the coefficients? Is there a button now? How many symmetries has the field $\mathbb Q(\sqrt[3]2, \omega)$ over $\mathbb Q(\omega)$, and how many over $\mathbb Q$?
+++ Ours
Over $\mathbb Q(\omega)$ there is a button, and a very simple one: $x \mapsto \omega x$. It comes home after three presses. The equation is still irreducible there. A number of degree $3$ over $\mathbb Q$ cannot lie in $\mathbb Q(\omega)$, which has the degree $2$. So there are three symmetries over $\mathbb Q(\omega)$.

Over $\mathbb Q$ the field has the degree $3 \cdot 2 = 6$. One can send $\sqrt[3]2$ to any of the three roots, and $\omega$ to $\omega$ or $\omega^2$. This gives at most six symmetries. All six exist. The button is one, and the exchange of $i$ with $-i$ is another. Repeated and combined they give three times two.
:::

It is the same with every cubic equation. The obstacle is $\delta$, and its square is a fraction.

:::try onesquare
Let $x^3 + px + q$ be irreducible over $\mathbb Q$, and let $D = -4p^3 - 27q^2$ not be the square of a fraction. Show that there is a button over the field $\mathbb Q(\sqrt D)$.
+++ A hint
Look at the formula for $b$ and $c$ once more. And is the equation still irreducible over $\mathbb Q(\sqrt D)$?
+++ Ours
The field $\mathbb Q(\sqrt D)$ has the degree $2$, and no root of an irreducible cubic equation lies in a field of degree $2$. So the equation stays irreducible. Now $\delta = \pm\sqrt D$ lies in the field of coefficients, and the formula
$$b, c = \frac12\left(-a \pm \frac\delta{3a^2 + p}\right)$$
calculates the other roots from $a$.
:::

So *one* square root is enough for a cubic equation. After that it has a button, and even our button: for the proof with the three numbers of sum $0$ used nothing of $\mathbb Q$, except that no number of it satisfies $z = 1 - \frac1z$. In $\mathbb Q(\omega)$ there is such a number, $-\omega$. There the button can be even simpler, as $x^3 = 2$ shows.

:::read R:dev.fld.symmetry.larger-base.what-is-left | Is anything left of the symmetries over a larger base?
What happens in general if one allows more numbers as coefficients, and which symmetries remain.
:::

## Roots that coincide

The second way to lose symmetry does not occur with fractions. Let us calculate with coefficients in which $1 + 1 = 0$. Let $K$ be the field of all fractions of polynomials in a letter $v$ whose coefficients are $0$ and $1$, and take the equation $x^2 = v$.

:::try coincide
Show that it has no root in $K$, and that in $K(\sqrt v)$ it has only one. How many symmetries has this field?
+++ A hint
If $a$ is a root, what is $-a$?
+++ Ours
If $\left(\frac{g}{h}\right)^2 = v$, then $g^2 = vh^2$. The degree on the left is even and on the right odd. So there is no root in $K$.

Let $a$ be a root. As $1 + 1 = 0$, we have $-a = a$, and $x^2 - v = x^2 - a^2 = (x - a)^2$. So $a$ is the only root. A symmetry must send $a$ to $a$. So there is only the one that does nothing, though nothing is missing and the degree is $2$.
:::

So the degree counts what there could be, and the symmetries count what there is. Where the two numbers agree, a field is as symmetric as it can be. The name for it is a *Galois extension*.

:::read R:dev.fld.symmetry.torsor.as-many-as-the-degree | When are there as many symmetries as the degree?
Several ways to say the same, and why all the places that a field can take are then equally good.
:::

:::found
- A field of degree $n$ with one generator has at most $n$ symmetries
- It has fewer if a root lies elsewhere or if roots coincide
- A cubic equation has a button as soon as one allows one square root in the coefficients
:::

# Your turn
@ What can one do with a button?

A button is a symmetry that one can calculate. In the problems that follow it helps to ask first what it does and what it leaves alone.

## Four problems

:::try formula
**One formula for three roots.** Solve $t^3 - st^2 + (s - 3)t + 1 = 0$ for every real $s$ with the calculator keys $\tan$ and $\arctan$.
+++ A hint
In the star $x = \frac12 + \frac{\sqrt3}2\tan\theta$, and the three lines stand at $\theta$, $\theta + 60^\circ$ and $\theta + 120^\circ$.
+++ Another hint
$\tan\theta + \tan(\theta + 60^\circ) + \tan(\theta + 120^\circ) = 3\tan3\theta$.
+++ Ours
With $u = \tan\theta$ the sum of the three tangents is
$$u + \frac{u + \sqrt3}{1 - \sqrt3u} + \frac{u - \sqrt3}{1 + \sqrt3u} = \frac{9u - 3u^3}{1 - 3u^2} = 3\tan3\theta .$$
So $s = \frac32 + \frac{3\sqrt3}2\tan3\theta$. The roots are
$$\frac12 + \frac{\sqrt3}2\tan\left(\theta + k \cdot 60^\circ\right), \quad k = 0, 1, 2, \qquad \theta = \frac13\arctan\frac{2s - 3}{3\sqrt3} .$$
For $s = 1$ the calculator gives $\theta = -3.63^\circ$ and the roots $0.4450$, $1.8019$ and $-1.2470$. (Here $\theta$ lies between $-30^\circ$ and $30^\circ$, and no tangent breaks.)
:::

:::try quarter
**Four presses.** The button $x \mapsto \frac{1 + x}{1 - x}$ comes home after four presses. Show that its rounds are the roots of
$$x^4 - s\,x^3 - 6\,x^2 + s\,x + 1 .$$
For which whole numbers $s$ does this polynomial factor over $\mathbb Q$?
+++ A hint
Two presses send $x$ to $-\frac1x$. Put $u = x - \frac1x$ for one pair and $v$ for the other. What are $u + v$ and $uv$?
+++ Another hint
If the polynomial has a quadratic factor with the root $x$, which root is the other one? Exclude the button itself.
+++ Ours
The four numbers are $x, -\frac1x$ and $y = \frac{1 + x}{1 - x}, -\frac1y$. So the polynomial is $(x^2 - ux - 1)(x^2 - vx - 1)$ with $u = x - \frac1x$ and $v = y - \frac1y$. One finds $v = \frac{(1 + x)^2 - (1 - x)^2}{1 - x^2} = \frac{4x}{1 - x^2} = -\frac4u$. So $uv = -4$, and with $s = u + v$ multiplying out gives the formula. The numbers $u$ and $v$ are the roots of $z^2 - sz - 4$.

If $s^2 + 16$ is a square, $u$ and $v$ are rational, and the polynomial factors. The squares $m^2 = s^2 + 16$ with whole numbers are found from $(m - s)(m + s) = 16$: both factors are even, so $s$ is $0$, $3$ or $-3$. For $s = 0$ it is $(x^2 - 2x - 1)(x^2 + 2x - 1)$, and for $s = 3$ it is $(x^2 - 4x - 1)(x^2 + x - 1)$.

Otherwise it is irreducible. There is no rational root, since the values at $1$ and $-1$ are $-4$. Suppose that there is a factor of degree $2$, and let $x$ be a root of it. It is irreducible, so $\mathbb Q(x)$ has a symmetry that sends $x$ to the other root and, done twice, does nothing. If the other root were $\frac{1 + x}{1 - x}$ or $\frac{x - 1}{x + 1}$, then done twice it would send $x$ to $-\frac1x$. Then $x^2 = -1$. But at $x = i$ the polynomial has the value $8 + 2si \neq 0$. So the other root is $-\frac1x$, and $u = x - \frac1x$ is rational. Then so is $v = s - u$, and $s^2 + 16 = (u - v)^2$ is a square.
:::

:::try twonames
**Two names.** Let $x$ be a root of $t^3 - t^2 - 2t + 1$, so $s = 1$. Show that $z = 2 - x - 2x^2$ is a root of the equation with $s = -5$. So the two fields are the same.
+++ A hint
Calculate $\frac1x$ as a polynomial in $x$, and then $x^\prime = 1 - \frac1x$.
+++ Another hint
It is enough to show that $z\,z^\prime = z - 1$ and that the sum is $-5$.
+++ Ours
From $x(x^2 - x - 2) = -1$ follows $\frac1x = 2 + x - x^2$. So $x^\prime = x^2 - x - 1$ and $x^{\prime\prime} = 1 - x - x^\prime = 2 - x^2$.

With $x^{\prime\prime} = 2 - x^2$ we have $x^2 = 2 - x^{\prime\prime}$, and so $z = 2 - x - 4 + 2x^{\prime\prime} = -2 - x + 2x^{\prime\prime}$. Press once: $z^\prime = -2 - x^\prime + 2x$. For the product use $x\,x^\prime = x - 1$, $x^\prime x^{\prime\prime} = x^\prime - 1$, $x^{\prime\prime}x = x^{\prime\prime} - 1$ and $x^2 = 2 - x^{\prime\prime}$:
$$z\,z^\prime = 4 + 2x^\prime - 4x + 2x + x\,x^\prime - 2x^2 - 4x^{\prime\prime} - 2x^{\prime\prime}x^\prime + 4x\,x^{\prime\prime}$$
$$= 4 + 2x^\prime - 2x + (x - 1) - (4 - 2x^{\prime\prime}) - 4x^{\prime\prime} - (2x^\prime - 2) + (4x^{\prime\prime} - 4) = -3 - x + 2x^{\prime\prime} .$$
This is $z - 1$. So $z^\prime = 1 - \frac1z$. And the sum of the three is $3 \cdot (-2) + (-1 + 2) \cdot 1 = -5$.
:::

:::try ring
**A ring of equal sums.** Let $n \ge 3$, and let $x_1, \dots, x_n$ be different real numbers with
$$x_1 + \frac1{x_2} = x_2 + \frac1{x_3} = \dots = x_n + \frac1{x_1} = k .$$
Which values can $k$ have? For which $n$ can $k$ be a fraction? Find a ring of four numbers.
+++ A hint
The button is $x \mapsto \frac1{k - x}$, with $\tau = k$ and $\Delta = 1$.
+++ Another hint
In the proof of the law there was $r = w + 2 + \frac1w$ with $w^n = 1$.
+++ Ours
As with three numbers: $n$ presses bring $x_1$ back. If they do not bring every number back, $x_1$ satisfies $x^2 - kx + 1 = 0$, and then $x_2 = x_1$. So the button comes home after $n$ presses, and not earlier, since the numbers are different. So $k^2 = w + 2 + \frac1w$, where $n$ is the smallest exponent with $w^n = 1$. With $w = \cos2\alpha + i\sin2\alpha$ this is $2 + 2\cos2\alpha = 4\cos^2\alpha$. So $k = \pm2\cos\frac{180^\circ j}n$, where $j$ and $n$ have no common factor. Each of these values occurs: begin with any number $x_1$ that does not lead to a break.

If $k$ is a fraction, then the button has rational coefficients, and $n$ is $3$, $4$ or $6$. For $n = 4$ and $n = 6$ it is $k^2 = 2$ and $k^2 = 3$. So only $n = 3$ remains, with $k = \pm1$.

Four numbers: $k = \sqrt2$. From $x_1 = 2\sqrt2$ one gets $-\frac{\sqrt2}2$, then $\frac1{\sqrt2 + \frac{\sqrt2}2} = \frac{\sqrt2}3$, then $\frac3{2\sqrt2} = \frac{3\sqrt2}4$, and then $\frac1{\sqrt2 - \frac{3\sqrt2}4} = 2\sqrt2$ again.
:::

## Still open

- **Prime names.** The number $s^2 - 3s + 9$ governs the field of our equation. For $s = 1, -1, 5, 7, 10, 11$ it is $7, 13, 19, 37, 79, 97$. Is it a prime for infinitely many whole numbers $s$? Nobody knows this for any expression of degree two. Already for $n^2 + 1$ it is an [old question](https://en.wikipedia.org/wiki/Landau%27s_problems).
- **Squares in a long round.** For five presses there are three constants $c$. For which numbers of presses $n$ is there a fraction $c$ such that $x \mapsto x^2 + c$ moves the $n$ roots of an irreducible equation in a round? With $c = 0$ and $c = -2$ one finds infinitely many $n$. Flynn, Poonen and Schaefer [ask](https://people.maths.ox.ac.uk/flynn/arts/art11.pdf) whether for large $n$ there are any others.

:::answer 3
Again, without looking at what you wrote before. **What makes an extension symmetric?** When are there as many symmetries as there could be, and what do they leave alone?
:::

:::ours
A field that is generated by one number can be turned into itself by sending this number to another root of its equation, if that root lies in the field. So there are at most as many symmetries as the degree says. An extension is symmetric if it reaches this bound. Then no root lies elsewhere and no two roots coincide, and each root is as good as any other. What all symmetries leave alone is then exactly the small field. So to be symmetric means that *the small field is what remains if one forgets which root one has*.

It is a property of the field and not of a formula. The same field can be turned by $1 - \frac1z$, by $x^2 - 2$ and by many other expressions. They are different descriptions of one movement. For three roots they can all be brought into one form.

Symmetry is rare, and it can be repaired. If roots are missing, one can add them. With a cubic equation one square root in the coefficients is enough. If roots coincide, adding does not help.
:::

:::found
- Symmetries are counted by roots that lie in the field, and the count is at most the degree
- If it is the degree, everything that no symmetry notices belongs to the small field
- The same button works with real numbers, with letters and with remainders, because it is only a calculation
:::
