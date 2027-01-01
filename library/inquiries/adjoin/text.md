title: The price of a root
question: What does it cost to give a polynomial a root?
design: adjoin
needs: polynomials and division with remainder; complex numbers; dimension of a vector space; calculating with remainders modulo a prime; continuous functions and nested intervals; the derivative of a polynomial; Fermat's theorem on powers modulo a prime (for one remark)
colour: #0d5c8c
form: chapters

# A new key
@ What does one get for one root?

Here is a poor calculator. It has no digits. It can add $1$, take away $1$, and turn a number over, so that $5$ becomes $\frac15$. With patience one reaches $\frac27$ or $-\frac{13}4$, but always a fraction, however long one presses.

Now somebody solders in one more key. It multiplies what is on the display by $\sqrt2$.

:::piece keys
:::

*Try to reach the numbers one after the other.* The display shows the exact value, and under it a decimal.

The first three can be done in a few steps. The last one, $\sqrt3$, is stubborn. One comes near it, and nearer still. (After a while the display has no room for the fractions. Imagine a longer one.) Is it only a matter of patience?

:::try kinds
Show that every number that ever appears on this calculator has the form $p + q\sqrt2$ with rational $p$ and $q$. Then show that $\sqrt3$ is not of this form.
+++ A hint
Three of the four keys are easy. For the fourth one multiply above and below by $p - q\sqrt2$.
+++ Another hint
If $\sqrt3 = p + q\sqrt2$, square both sides.
+++ Ours
We begin with $0$. Adding or taking away $1$ changes only $p$. Multiplying gives $(p + q\sqrt2)\sqrt2 = 2q + p\sqrt2$. And if $p + q\sqrt2 \ne 0$, then
$$\frac1{p + q\sqrt2} = \frac{p - q\sqrt2}{p^2 - 2q^2} .$$
The number below is not $0$: otherwise either $q = 0$ and then $p = 0$, or $\sqrt2 = \pm\frac pq$ would be a fraction. So the result has the same form again.

Let $\sqrt3 = p + q\sqrt2$. Then $3 = p^2 + 2q^2 + 2pq\sqrt2$. As $\sqrt2$ is no fraction, $pq = 0$. If $q = 0$, then $\sqrt3$ is a fraction. If $p = 0$, then $3 = 2q^2$, and $\sqrt6 = 2|q|$ is a fraction. Neither is true.
:::

So the new key does not bring all numbers, but it brings more than one. With $\sqrt2$ one also gets $\sqrt8$ and $\sqrt{50}$. One even gets $\sqrt{3 + 2\sqrt2}$, which looks like a root of a root and is only $1 + \sqrt2$. All these numbers together are described by *two* fractions, $p$ and $q$.

Now replace the key $\times \sqrt2$ by a key $\times c$ with $c = \sqrt[3]2$, and begin again with the fractions. Now two of them are not enough. We meet $c$ and $c^2$, and $c^3 = 2$ is nothing new. So the sums and products are the numbers
$$p + qc + rc^2$$
with three fractions $p$, $q$, $r$. (None of the three can be saved: $x^3 - 2$ has no rational root, so it does not fall apart, and the law below says that a number has only one such form.)

And what if one divides?

:::try turnover
Write $\frac1{1 + c}$ and $\frac1{1 + c + c^2}$ in the form $p + qc + rc^2$.
+++ A hint
Do you know a product with a factor $1 + c$ that is easy to calculate? Think of $1 + x^3$ and of $x^3 - 1$.
+++ Ours
We have $(1 + c)(1 - c + c^2) = 1 + c^3 = 3$. So $\frac1{1+c} = \frac13 - \frac13c + \frac13c^2$.

And $(c - 1)(c^2 + c + 1) = c^3 - 1 = 1$. So $\frac1{1 + c + c^2} = c - 1$.
:::

Was this luck? It was not. Let $K$ be the numbers we have, for instance the rational ones. We only need that one can add, subtract, multiply and divide by everything except $0$ in $K$, with the usual laws of calculation. In particular $xy = yx$, and $0 \ne 1$. Such a set of numbers is called a **field**. Let $a$ lie in a field that contains $K$. Let $a$ be a root of a polynomial $f$ of degree $n$ with coefficients in $K$, and let $f$ be **irreducible** over $K$: it is not constant, and it is not a product of two polynomials of smaller degree with coefficients in $K$.

:::law What one root brings
The numbers that one gets from $K$ and $a$ by adding, subtracting, multiplying and dividing are exactly
$$p_0 + p_1a + p_2a^2 + \dots + p_{n-1}a^{n-1}$$
with $p_0, \dots, p_{n-1}$ in $K$, and each of them has only one such form.
:::

:::try oneform
Show first that the form is unique. For this take a polynomial $h \ne 0$ of smallest degree with coefficients in $K$ and $h(a) = 0$, and divide $f$ by $h$.
+++ A hint
What is the value of the remainder at $a$?
+++ Ours
Let $f = hk + r$, with $r = 0$ or $r$ of smaller degree than $h$. Put in $a$: $0 = 0 + r(a)$. As $h$ had the smallest degree, $r = 0$. So $h$ divides $f$. But $f$ is irreducible, and $h$ is no constant, since $h(a) = 0$. So $h$ has the degree $n$.

If a number had two forms, their difference would be a polynomial of degree less than $n$ that is $0$ at $a$ and is not the polynomial $0$. There is none.
:::

:::try allofthem
Now show that nothing else is needed, not even for division.
+++ A hint
For products: how does one get rid of $a^n$?
+++ Another hint
For division: the numbers of this form are a vector space of dimension $n$ over $K$. Let $y \ne 0$ be one of them. What does multiplication by $y$ do with this space?
+++ Ours
$f(a) = 0$ expresses $a^n$ by lower powers. So every product can be brought to the form with powers below $n$. Call the space of all these numbers $V$. By the uniqueness it has the dimension $n$ over $K$.

Let $y \ne 0$ be in $V$. The map $x \mapsto yx$ goes from $V$ to $V$, it is linear, and only $0$ goes to $0$. A linear map of this kind from a space of finite dimension to itself reaches everything. So it reaches $1$: there is an $x$ in $V$ with $yx = 1$. So $\frac1y$ is in $V$.
:::

We write $K(a)$ for these numbers. It is a field again, and a space of dimension $n$ over $K$. We call $n$ the **price** of $a$ over $K$. One pays with room: each number of the new world takes $n$ numbers of the old one. The library calls it the [degree](A:fld.tower.degree-notation).

:::try bargain
What does one have to pay over $\mathbb{Q}$ to give the polynomial $x^4 + 4$ a root?
+++ A hint
Not $4$. Add and subtract $4x^2$.
+++ Ours
$x^4 + 4 = (x^2 + 2)^2 - (2x)^2 = (x^2 + 2x + 2)(x^2 - 2x + 2)$. The first factor has the roots $-1 \pm i$. No rational number is a root of a square plus one, so this factor is irreducible, and the price is $2$.
:::

So before one buys, one should look whether the polynomial falls apart. An irreducible polynomial has a fixed price.

One word on the constant polynomials. A constant other than $0$ has no root, and every number is a root of the polynomial $0$. So whenever we buy roots or say that there are some, *the polynomial is not constant*.

:::answer 0
**What does it cost to give a polynomial a root?** What does one get for the money? And what would you like to know before you pay?
:::

# Sheets of paper
@ Which of the roots did one buy?

Take a sheet of A4 paper. Its long side is $\sqrt2$ times its short side, if we take it exactly, and all the other sizes A3, A5, A6 have the same shape. This is why two sheets of one size, laid side by side, make a sheet of the next one.

Take finitely many sheets of this shape, as many as you like, of any sizes, even of sizes that no shop has. Lay them down upright or on their sides, without overlapping. *Can you fill a square exactly, so that nothing sticks out?*

It looks as if there must be a way. One can choose the sizes freely, and there may be a thousand of them. Try it for a while with a pencil.

Other shapes can do it. Take rectangles whose sides have the ratio $1 : r$ with $r = 2 + \sqrt2$. This number is a root of $x^2 - 4x + 2$. Divide $r^2 - 4r + 2 = 0$ by $r$:
$$r + \frac2r = 4 .$$
Read this as a plan for building. In a strip of height $1$ put one rectangle that lies, of length $r$, and beside it two that stand, each $\frac1r$ wide. The strip has the length $4$. Four such strips make a square.

:::piece tiles
:::

*Choose the two numbers of the equation $x^2 - px + q = 0$.* Can you find a square made of six rectangles? And what does the piece say when $q$ is negative?

:::try recipe
Let $p$ and $q$ be positive rational numbers, and let $x^2 - px + q$ have a real root $r$. Show that one can cut a square into finitely many rectangles with sides in the ratio $1 : r$.
+++ A hint
Out of equal copies one can make a rectangle that is $k$ times as long and $m$ times as high.
+++ Another hint
Which lengths does a strip of height $1$ need?
+++ Ours
As $r^2 + q = pr$ and $p, q > 0$, the number $r$ is positive, and $r + \frac qr = p$.

Let $q = \frac ab$ with positive whole numbers. A rectangle of height $\frac1b$ and width $\frac1{br}$ has the right shape. Put $b$ of them on top of one another and $a$ such columns side by side: a rectangle of height $1$ and width $\frac a{br} = \frac qr$. Beside it lay one of height $1$ and width $r$. This gives a rectangle of height $1$ and width $p$.

Let $p = \frac cd$. Then $d$ copies side by side and $c$ on top of one another make a rectangle of width $c$ and height $c$.
:::

The equation has two roots, and the plan never asks which one it is given. With $2 - \sqrt2 = 0.5857\dots$ in place of $2 + \sqrt2 = 3.4142\dots$ the same strips are built from rectangles of another shape. Both squares are correct, for both numbers satisfy the same equation.

This is a general fact, and the first thing to know about buying roots.

:::law Twins
Let $f$ be irreducible over $K$, and let $a$ and $a'$ be roots of $f$. Every equation $g(a) = 0$ with a polynomial $g$ over $K$ is also true for $a'$.
:::

:::try twins
Prove it. Then show that $p_0 + p_1a + \dots \mapsto p_0 + p_1a' + \dots$ is a map from $K(a)$ to $K(a')$ that keeps sums and products.
+++ A hint
A polynomial of smallest degree with root $a$ divides others: take the remainder.
+++ Ours
Let $g(a) = 0$. Divide $g$ by $f$. The remainder has a degree below $n$ and is $0$ at $a$, so it is the polynomial $0$. So $g = fk$, and $g(a') = 0$.

Sums are clear. For a product let $u(a)$ and $v(a)$ be two numbers with polynomials $u$ and $v$ of degree below $n$, and let $w(a)$ be the form of their product. Then the equation $u(a)v(a) - w(a) = 0$ is true. So it is true for $a'$.
:::

So whoever begins with rational numbers and the key, only adds, subtracts, multiplies, divides and asks whether two numbers are equal *cannot find out whether the key says $\sqrt2$ or $-\sqrt2$*. Solder in the other one, and everything goes on as before. We write $\hat x$ for what becomes of a number $x$ of $\mathbb{Q}(\sqrt2)$ in this exchange: $\hat x = p - q\sqrt2$ for $x = p + q\sqrt2$.

But a sheet of paper has a *size*. One cannot build with the length $-\sqrt2$. Is this of any importance, if nobody mentions it?

:::try paper
Suppose that a square with side $1$ is put together from finitely many sheets with sides in the ratio $1 : \sqrt2$. The edges of the sheets are parallel to those of the square. The sheets fill the square and overlap at most along their edges. Let all their sides first be numbers in $\mathbb{Q}(\sqrt2)$. For a rectangle of width $w$ and height $h$ look at $\hat w\,\hat h$ instead of the area. Find a contradiction.
+++ A hint
Lengthen all the lines of the cutting right across the square. What do the areas of the small pieces add up to, and what do the new numbers add up to?
+++ Another hint
A sheet has the sides $x$ and $\sqrt2\,x$. What is its new number? Which sign has it?
+++ Ours
Lengthen all lines. Then the width of the square is cut into parts $u_1, \dots, u_k$ and its height into parts $v_1, \dots, v_m$. These are differences of sums of sides, so they are in $\mathbb{Q}(\sqrt2)$ too. As the hat keeps sums, each sheet of width $u_1 + u_2$ and height $v_1$ has the number $\hat u_1\hat v_1 + \hat u_2\hat v_1$, and so on. So the numbers of all sheets together are the sum of all products $\hat u_i\hat v_j$. This is
$$(\hat u_1 + \dots + \hat u_k)(\hat v_1 + \dots + \hat v_m) = \hat1 \cdot \hat1 = 1 .$$
But a sheet with the sides $x$ and $\sqrt2\,x$ has the number $\hat x \cdot (-\sqrt2\,\hat x) = -\sqrt2\,\hat x^2$, whether it stands or lies. This is not positive. A sum of such numbers is not $1$.
:::

The sheets might have other sizes, with $\pi$ in them, say. This does not help them.

:::try allsizes
Remove the assumption that all sides are in $\mathbb{Q}(\sqrt2)$.
+++ A hint
Finitely many sides generate a space of finite dimension over $\mathbb{Q}(\sqrt2)$. Choose a basis that contains $1$.
+++ Ours
Let $V$ be all sums of the sides of the sheets and of the number $1$ with coefficients in $F = \mathbb{Q}(\sqrt2)$. This is a space of finite dimension over $F$. Choose a basis $v_1 = 1, v_2, \dots, v_s$. Each $x$ in $V$ is $x = x_1v_1 + \dots + x_sv_s$ with $x_i$ in $F$ in exactly one way. Put $\varphi(x) = \hat x_1$. Then
$$\varphi(x + y) = \varphi(x) + \varphi(y), \quad \varphi(\sqrt2\,x) = -\sqrt2\,\varphi(x), \quad \varphi(1) = 1 .$$
These are the only properties of the hat that we have used. The parts $u_i$ and $v_j$ are in $V$: from any sheet one can go to the left edge of the square from neighbour to neighbour, and the way is a sum of widths. So the same calculation with $\varphi$ gives $1$ on the one side and a sum of numbers $-\sqrt2\,\varphi(x)^2$ on the other.
:::

So a square cannot be cut into finitely many sheets of paper, and *the reason is a number that is nowhere to be seen*. No sheet has the side $-\sqrt2$, and nobody mentioned it. It comes with the equation.

The same idea with other hats shows [which rectangles can be cut into finitely many squares](A:comb.tilings.squares): only those whose sides have a rational ratio.

The golden rectangle has the ratio $g = \frac{1 + \sqrt5}2$, a root of $x^2 - x - 1$. The other root $\frac{1 - \sqrt5}2$ is negative. So finitely many golden rectangles do not fill a square either. But $g^2 = \frac{3 + \sqrt5}2$ has the twin $\frac{3 - \sqrt5}2 > 0$ and the equation $x^2 - 3x + 1$, and with this shape six rectangles are enough.

:::law Squares from one shape
Let $r > 0$ be a root of a quadratic polynomial that is irreducible over $\mathbb{Q}$, and let $s$ be the other root. A square can be cut into finitely many rectangles with sides in the ratio $1 : r$, parallel to those of the square, exactly if $s > 0$.
:::

If $s > 0$, then $p = r + s$ and $q = rs$ are positive, and the plan works. If $s < 0$, the calculation with the sheets works, with $s$ in place of $-\sqrt2$. The same calculation works for a root $r$ of any irreducible polynomial and any real twin $s < 0$. For all $r$ there is a complete answer: it can be done exactly if $r$ is a root of a rational polynomial other than $0$ and all its twins, the complex ones too, have a positive real part. Chris Freiling and David Rinne proved this in 1994, and Miklós Laczkovich and George Szekeres in 1995 ([a summary](https://www.matem.unam.mx/~omar/notes/tiling.html)).

:::found
- What one root brings: $n$ coefficients, and with them all four kinds of calculation
- Equations with coefficients in $K$ cannot tell the roots of an irreducible polynomial over $K$ from one another
- A square that cannot be cut into finitely many sheets of paper, because of a root that is no length
:::

# Made to order
@ What if nobody has such a root?

Up to now there was a number in the drawer. We knew $\sqrt2$ as a point of the number line and only asked what it brings. And $x^2 + 1$? No real number is a root of it. If there is none, one makes one.

Write down expressions $p + qt$ with real $p$ and $q$ and a letter $t$. Calculate with them as with polynomials, and whenever $t^2$ appears, replace it by $-1$. Then $t^2 + 1$ is $0$. That is all, and one has the complex numbers. What is $t$? *Something of which one knows only that $t^2 = -1$.*

Is this allowed for every equation, and with all kinds of numbers? Let us take numbers of which there are few. Modulo $2$ there are only $0$ and $1$, with $1 + 1 = 0$. The polynomial $x^2 + x + 1$ has the value $1$ at both. So it has no root. Write $t$ for one, and replace $t^2$ by $t + 1$, which is the same as $-t - 1$. Now there are four numbers: $0$, $1$, $t$, $t + 1$.

:::piece world
:::

*Press two numbers to multiply them.* Look for a partner for each number other than $0$, so that the product is $1$. In two of the four worlds some of these numbers have no partner. What does one find there instead?

:::try zero
In the world modulo $3$ with $t^2 = 1$, there are two numbers other than $0$ with the product $0$. Find such a pair. What does the polynomial $x^2 - 1$ have to do with it?
+++ Ours
$(t + 1)(t + 2) = t^2 + 3t + 2 = 1 + 0 + 2 = 0$. The polynomial falls apart: modulo $3$ we have $x^2 - 1 = (x + 1)(x + 2)$. The factors become numbers that are not $0$, since they have a smaller degree. Their product becomes $0$. And neither of them can have a partner: from $yz = 1$ and $yw = 0$ would follow $w = zyw = 0$.
:::

:::law Roots to order
Let $K$ be any field, and let $f$ be an irreducible polynomial of degree $n$ over $K$. The expressions $p_0 + p_1t + \dots + p_{n-1}t^{n-1}$ with coefficients in $K$ form a field, if one adds them as polynomials and replaces each product by its remainder on division by $f$. In this field the remainder of $t$ is a root of $f$. (For $n \ge 2$ this remainder is $t$ itself, and for $n = 1$ it is a number of $K$.)
:::

:::try made
Why does it make no difference whether one takes the remainder after each step or only at the end? And why can one divide?
+++ A hint
Two polynomials have the same remainder exactly if $f$ divides their difference.
+++ Another hint
For division use the same map as for $K(a)$, multiplication by a fixed number. When could a product of two remainders have the remainder $0$?
+++ Ours
If $f$ divides $u - u'$ and $v - v'$, then it divides $uv - u'v' = u(v - v') + v'(u - u')$ and also $u + v - (u' + v')$. So one may replace anything by its remainder at any time. So the laws for sums and products that hold for polynomials hold for the remainders as well: order and brackets do not matter, and one may multiply out. (Not everything stays: the degree of a product need not be the sum of the degrees.)

Let $y \ne 0$ and $z \ne 0$ be remainders, that is, polynomials with degrees below $n$. Suppose that $f$ divides $yz$. Keep $y$, and let $z \ne 0$ have the smallest possible degree with this property. Divide: $f = zk + r$. Then $f$ divides $yr = yf - yzk$, so $r = 0$. So $z$ divides $f$ and has a smaller degree. As $f$ is irreducible, $z$ is constant. But then $f$ divides $y$, which has a smaller degree too. So $yz$ never has the remainder $0$. So multiplication by $y$ is a linear map of a space of dimension $n$ to itself that sends only $0$ to $0$. It reaches $1$.

Now put the remainder of $t$ into $f$. As one may replace anything by its remainder, the result is the remainder of $f$ on division by $f$, that is, $0$.
:::

So every polynomial that is not constant has a root somewhere: take an irreducible factor and make one. The new field belongs to the coefficients and not to any number line. If one had already a root $a$ of the *same* irreducible factor, the new field is not larger or smaller than $K(a)$. By the twins it is *the same*, with another name for the key.

Repeat it, and a polynomial falls into factors of degree $1$ in the end, since each round takes off at least one factor. This works even where nobody knows whether there are any roots. The library calls the smallest such field a [splitting field](A:ring.splitting.field).

## A shop with one article

Among the rational numbers $\sqrt2$ was no help with $\sqrt3$. Modulo $3$ there are nine numbers $p + qt$ with $t^2 = -1$. The polynomial $x^2 + x + 2$ has no root modulo $3$ either. Do we have to pay again?

:::try nine
Find a root of $x^2 + x + 2$ among the nine numbers.
+++ A hint
Complete the square, as at school. Which number is $\frac12$ modulo $3$?
+++ Ours
Modulo $3$ we have $x^2 + x + 2 = x^2 - 2x + 2 = (x - 1)^2 + 1$. So $x - 1 = \pm t$, and the roots are $1 + t$ and $1 - t = 1 + 2t$.
:::

:::try onefits
Let $p$ be an odd prime, and let $d$ be a number that is no square modulo $p$. Show that with one root of $x^2 - d$ *every* quadratic polynomial modulo $p$ gets its roots.
+++ A hint
How many of the numbers $1, \dots, p - 1$ are squares?
+++ Another hint
Let $e$ be another number that is no square. Multiply all numbers by $d$. Where do the squares go?
+++ Ours
In $1, \dots, p-1$ exactly the two numbers $x$ and $-x$ have the same square. So half of these numbers are squares. Multiplication by $d$ sends different numbers to different ones, and squares to numbers that are no squares: from $dx^2 = y^2$ would follow $d = (y/x)^2$. So it sends the one half onto the other. So for each $e$ that is no square we have $e = dx^2$ for some $x$, and with $\sqrt d$ also $\sqrt e = x\sqrt d$.

By completing the square each quadratic equation becomes $(x - m)^2 = e$ (here one divides by $2$, so $p$ must be odd). So its roots are there.
:::

In this shop there is only one article of price $2$. Whoever has one of these roots has them all. It is so for each degree $n$: one root of an irreducible polynomial of degree $n$ modulo $p$ brings all roots of every irreducible polynomial of the same degree, since [all fields with the same finite number of elements are the same](A:fld.power.one-field). So whether one purchase helps with another says something about the numbers with which one began.

:::read R:dev.fld.power.one-field.eight-elements | Is there a field with $8$ elements, and is there only one?
Here one looks for a field with $8$ elements. There are two polynomials that would do, and one finds a root of the one among the numbers of the other.
:::

:::answer 1
**What does it cost to give a polynomial a root?** What do you say now if the polynomial has no root anywhere? And if somebody asks which root he will get?
:::

# Two purchases
@ Does one root help with another?

Somebody has bought $a$ at the price $m$ and now wants $b$ as well. The second root may have become cheaper, for over $K(a)$ its polynomial may fall apart. Let $n'$ be what it costs now.

:::law Prices multiply
If $a$ has the price $m$ over $K$ and $b$ the price $n'$ over $K(a)$, then both together have the price $mn'$: the numbers $a^ib^j$ with $i < m$ and $j < n'$ are a basis of $K(a, b)$ over $K$. The order in which one buys makes no difference to the total.
:::

The library has this law [for all fields](A:fld.tower.degree). From here on we calculate prices over $\mathbb{Q}$, unless another field is named.

:::try twosteps
Prove the law, for any field $K$. Then find the price of $\sqrt2$ and $\sqrt[3]2$ together over $\mathbb{Q}$, without any calculation.
+++ A hint
Each number of $K(a, b)$ has coordinates in $K(a)$, and each of these has coordinates in $K$.
+++ Another hint
For the second question: which numbers must divide the total price?
+++ Ours
Each number of $K(a, b)$ is $c_0 + c_1b + \dots$ with $c_j$ in $K(a)$ in exactly one way, and each $c_j$ is a sum of powers of $a$ with coefficients in $K$ in exactly one way. Put these together. So the price is the dimension of $K(a, b)$ over $K$, and this space does not know in which order it was bought.

The total for $\sqrt2$ and $\sqrt[3]2$ is $2$ times something, and also $3$ times something. So it is divisible by $6$. It is at most $2 \cdot 3$, since over the larger field $\sqrt[3]2$ is still a root of $x^3 - 2$. So it is $6$.
:::

We have learned something without looking: $x^3 - 2$ is still irreducible when $\sqrt2$ is there. *Two prices without a common divisor greater than $1$ do not disturb each other.* And if there is such a common divisor, help is possible, but not certain. $\sqrt2$ and $\sqrt3$ cost $4$, but $\sqrt2$ and $\sqrt8$ only $2$.

Here is a pair in which one would not expect help. Take the polynomial $x^6 + 108$. Buy one of its six roots $a$ and calculate:
$$\left(\frac{a^4}{18}\right)^3 = \frac{a^{12}}{5832} = \frac{108^2}{5832} = 2 .$$
So one owns a cube root of $2$. And that is not all. Since $a^6 = -108$, the number $\frac{a^3}6$ is a square root of $-3$. With it one has the third roots of one, and so *all three* roots of $x^3 - 2$. (Here one also sees why $x^6 + 108$ is irreducible. The price of $a$ is divisible by $3$ because of the cube root, and by $2$ because of $\sqrt{-3}$. So it is $6$.)

And the other way round? If one owns $c$ with $c^3 = 2$, what does it bring for $x^6 + 108$? Certainly no root, for $6$ does not divide $3$. But perhaps a factor.

:::piece pairs
:::

*Each cell is a pair, a root of the one polynomial and a root of the other. Press a cell.* All pairs light up that satisfy the same equations with rational coefficients. Go on until every cell has a colour. Then read the rows and the columns.

:::try cells
Let $f$ and $g$ be irreducible over $\mathbb{Q}$, of degrees $m$ and $n$. Two pairs $(a, b)$ and $(a', b')$ of roots are *alike* if every equation $P(a, b) = 0$ with a polynomial $P$ over $\mathbb{Q}$ is also true for $(a', b')$. Fix $a$. Show that the pairs in the row of $a$ that are alike to $(a, b)$ belong to the roots of one irreducible factor of $g$ over $\mathbb{Q}(a)$.
+++ A hint
Let $g_1$ be the irreducible factor of $g$ over $\mathbb{Q}(a)$ with $g_1(b) = 0$. Its coefficients are polynomials in $a$.
+++ Ours
A polynomial $P(a, y)$ is a polynomial in $y$ over $\mathbb{Q}(a)$. If $b'$ is another root of $g_1$, then $b$ and $b'$ are twins over $\mathbb{Q}(a)$. So each equation $P(a, b) = 0$ is true for $b'$.

Conversely let $(a, b')$ be alike to $(a, b)$. Write $g_1(b) = 0$ as an equation $P(a, b) = 0$. It is true for $b'$, so $b'$ is a root of $g_1$.
:::

:::try mutual
Show that a colour has equally many cells in every row, and equally many in every column. Then show: *$g$ falls into as many factors over $\mathbb{Q}(a)$ as $f$ over $\mathbb{Q}(b)$*, and if a factor of $g$ has the degree $e$ and the matching factor of $f$ the degree $d$, then $me = nd$.
+++ A hint
All rows are twins of one another.
+++ Another hint
Count the cells of one colour in two ways. An irreducible polynomial of degree $n$ over $\mathbb{Q}$ has $n$ different roots. So a factor of degree $e$ over a larger field has $e$ different roots.
+++ Ours
Let $a'$ be another root of $f$. The map $\mathbb{Q}(a) \to \mathbb{Q}(a')$ that sends $a$ to $a'$ keeps sums and products. It sends the factorisation of $g$ over $\mathbb{Q}(a)$ to that over $\mathbb{Q}(a')$. The factor $g_1$ becomes $g_1'$. If $b'$ is a root of $g_1'$, then every equation $P(a, b) = 0$ is also true for $(a', b')$. For it says that $g_1$ divides $P(a, y)$, so $g_1'$ divides $P(a', y)$. So the colour of $(a, b)$ occurs in each row, with at least $\deg g_1' = \deg g_1 = e$ cells. The way back from $a'$ to $a$ shows in the same manner that there are no more. (The roots are different: a multiple root of $g$ would be a common root of $g$ and its derivative, and as an irreducible polynomial divides every polynomial that has a root in common with it, $g$ would divide its derivative, which has a smaller degree and is not $0$.)

The same is true for the columns, with $d$ cells. Each colour occurs in each row. So the number of colours is the number of factors of $g$ over $\mathbb{Q}(a)$, and also that of the factors of $f$ over $\mathbb{Q}(b)$. The colour has $m$ rows with $e$ cells each, and $n$ columns with $d$ cells each. So $me = nd$.
:::

So help is mutual, but not in the way in which one would say it first. "If $c$ comes from $a$, then $a$ comes from $c$" is false. True is: *if one polynomial falls apart, so does the other, into as many pieces.* For $x^3 - 2$ over $\mathbb{Q}(a)$ there are three factors of degree $1$. So $x^6 + 108$ has three factors over $\mathbb{Q}(c)$, each of degree $2$. Here they are:
$$(x^2 + 3c^2)(x^2 + 3cx + 3c^2)(x^2 - 3cx + 3c^2) .$$
Who would have looked for that? [For all fields](A:fld.adjoin.reciprocity) it is proved with one ring that is read in two ways. There a factor may occur several times, and the matching one then occurs as many times.

The equation $me = nd$ says more. Let $t$ be the greatest common divisor of $m$ and $n$. Then $e$ is a multiple of $\frac nt$. Over $\mathbb{Q}$ the $n$ roots of $g$ are different, and each belongs to one piece, so the degrees $e$ of all pieces add up to $n$. So *the common divisor $t$ is written as a sum, with one summand for each piece.* For $6$ and $3$ it is $3 = 1 + 1 + 1$. If $t = 1$, there is only one summand, and nothing falls apart. For $x^2 - 2$ and $x^2 - 3$ we have $2 = 2$, and for $x^2 - 2$ and $x^2 - 8$ we have $2 = 1 + 1$.

And because help is mutual, one may ask the easier of two questions.

:::try easier
For $n \ge 1$ the polynomial $x^n - 2$ is irreducible over $\mathbb{Q}$. Use this, and show that it is still irreducible over $\mathbb{Q}(i)$. So $i$ is of no help, whatever $n$ is.
+++ A hint
Do not look for factors of $x^n - 2$. Turn the question round.
+++ Ours
Compare $x^n - 2$ and $x^2 + 1$. Over $\mathbb{Q}(i)$ the first falls into as many factors as the second over $\mathbb{Q}(\sqrt[n]2)$. But all numbers in $\mathbb{Q}(\sqrt[n]2)$ are real, and $x^2 + 1$ has no real root. So it does not fall apart there. There is one piece, and so there is one piece on the other side.
:::

## One key for two

A calculator with many keys is expensive. One would like to have one key in place of two. From now on the calculator may be better than the first one: one may add, subtract, multiply and divide any two numbers that one already has.

:::try sumkey
Show that the single key $d = \sqrt2 + \sqrt3$ is as good as the two keys $\sqrt2$ and $\sqrt3$, that is, $\mathbb{Q}(d) = \mathbb{Q}(\sqrt2, \sqrt3)$.
+++ A hint
Calculate $\frac1d$, or $d^3$.
+++ Ours
$\frac1d = \frac{\sqrt3 - \sqrt2}{3 - 2} = \sqrt3 - \sqrt2$. So $\sqrt3 = \frac12\bigl(d + \frac1d\bigr)$ and $\sqrt2 = \frac12\bigl(d - \frac1d\bigr)$. And $d$ is made from $\sqrt2$ and $\sqrt3$.
:::

:::try onekey
Let $a$ and $b$ be roots of irreducible polynomials $f$ and $g$ over $\mathbb{Q}$. Show that for all but finitely many rational $k$ the number $d = a + kb$ brings both.
+++ A hint
Choose $k$ such that $a + kb$ is different from all $a' + kb'$ in which $a'$ is a root of $f$ and $b' \ne b$ a root of $g$.
+++ Another hint
The number $b$ is a root of $g(x)$ and of $f(d - kx)$. What is their greatest common divisor?
+++ Ours
From $a + kb = a' + kb'$ with $b' \ne b$ follows $k = \frac{a' - a}{b - b'}$. These are finitely many numbers. Let $k$ be none of them.

The polynomials $g(x)$ and $f(d - kx)$ have coefficients in $\mathbb{Q}(d)$, and both are $0$ at $b$. If $b'$ is another common root, then $a' = d - kb'$ is a root of $f$, and $a' + kb' = d = a + kb$, against the choice of $k$. So $b$ is the only common root, and it is a simple root of $g$. So the greatest common divisor is $x - b$. One finds it with the algorithm of Euclid, which only adds, subtracts, multiplies and divides coefficients. So $b$ is in $\mathbb{Q}(d)$, and $a = d - kb$ as well.
:::

So any finite number of purchases over $\mathbb{Q}$ can be replaced by [a single one](A:fld.galois.primitive), at the same total price. It will save a lot of work.

# The whole bill
@ What do all roots of one equation cost?

Let $f$ have degree $n$. The first root costs at most $n$. Over the new field $f$ is $(x - a)$ times a polynomial of degree $n - 1$. So the second root costs at most $n - 1$, the third at most $n - 2$. In the end
$$n \cdot (n-1) \cdots 2 \cdot 1 = n!$$
is the most that all roots together can cost. But often there is a discount.

:::piece bill
:::

*Buy the roots one after the other, in the order you like.* What is free lights up by itself. Try different orders with the same equation. What changes, and what stays?

Take $x^5 - 2$. The first root costs $5$. The next one is $\zeta$ times the first, where $\zeta \ne 1$ is a fifth root of one. The polynomial of $\zeta$ is $x^4 + x^3 + x^2 + x + 1$. It is [irreducible over the integers](A:ring.reduction.prime-sum), and so [also over $\mathbb{Q}$](A:ring.content.transfer), since its leading coefficient is $1$. And $4$ and $5$ have no common divisor greater than $1$. So $\zeta$ still costs $4$. Then three roots are free, for one has $\zeta$ and all its powers. The bill is $20$ and not $120$.

The five numbers $2\cos\frac{2\pi k}{11}$ for $k = 1, \dots, 5$ are the roots of
$$x^5 + x^4 - 4x^3 - 3x^2 + 3x + 1 .$$
Here the bill is $5$. Buy one, and all others are free.

:::try eleven
Why? Find a calculation that leads from one of these numbers to another one, and from there to the next, until all five have been visited. Then show that the first one really costs $5$. And why are these numbers the roots of this polynomial?
+++ A hint
$\cos 2\alpha = 2\cos^2\alpha - 1$.
+++ Another hint
For the last question let $z$ be an eleventh root of one other than $1$, and $x = z + \frac1z$. Write $z^j + \frac1{z^j}$ as a polynomial in $x$.
+++ Ours
*The polynomial.* Let $z = \cos\alpha + i\sin\alpha$ with $\alpha = \frac{2\pi k}{11}$. Then $z^{11} = 1$ and $x = 2\cos\alpha = z + z^{-1}$. Put $S_j = z^j + z^{-j}$. Then $S_0 = 2$, $S_1 = x$ and $S_{j+1} = xS_j - S_{j-1}$. So
$$\begin{aligned}S_2 &= x^2 - 2, & S_3 &= x^3 - 3x,\\ S_4 &= x^4 - 4x^2 + 2, & S_5 &= x^5 - 5x^3 + 5x .\end{aligned}$$
The sum of all eleven powers of $z$ is $0$. So $1 + S_1 + S_2 + S_3 + S_4 + S_5 = 0$, and this is $x^5 + x^4 - 4x^3 - 3x^2 + 3x + 1 = 0$. The five numbers are different, since the cosine falls between $0$ and $\pi$. So they are all the roots.

*The walk.* 
If $x = 2\cos\alpha$, then $x^2 - 2 = 2\cos 2\alpha$. So "square and take away $2$" doubles $k$. From $k = 1$ one comes to $2$, $4$, $8$, $16$. As $\cos$ does not change when the angle becomes $2\pi$ less that angle, $8$ is the same as $3$ (for $11 - 8 = 3$). And $16$ is a full turn more than $5$. So the walk is $1, 2, 4, 3, 5$, and all five are visited. The next step leads from $5$ to $10$, which is the same as $1$.

So each root comes from the one before it, and the walk closes. So each root brings all the others, and all roots have the same price. So all irreducible factors of the polynomial have the same degree, and it divides $5$. It is not $1$, for only $1$ and $-1$ could be rational roots, and they are none. So the first root costs $5$, and the others are free.
:::

:::try fact
Let $K$ be any field, and let $f$ be a polynomial of degree $n \ge 1$ over $K$. Show that the price of all its roots over $K$ is a *divisor* of $n!$, and not only at most $n!$.
+++ A hint
Induction on $n$, for all fields at once. Treat irreducible polynomials and products separately.
+++ Another hint
Why is $\frac{(a+b)!}{a!\,b!}$ a whole number?
+++ Ours
For $n = 1$ the price is $1$. Let $n > 1$, and let the claim be true for smaller degrees over every field.

If $f$ is irreducible over $K$, the first root $a$ costs $n$. What is left are the roots of $\frac f{x - a}$, a polynomial of degree $n - 1$ over $K(a)$. They cost a divisor of $(n-1)!$. The product is a divisor of $n!$.

If $f$ is reducible, then $f = gh$ with degrees $k$ and $l$ that are both at least $1$, and $k + l = n$. Buy first all roots of $g$. The price is a divisor of $k!$. Then buy those of $h$ over the new field. The price is a divisor of $l!$. So the total divides $k!\,l!$, and this divides $n!$, for the quotient is the number of ways to choose $k$ things from $n$.
:::

## What the bill counts

So the bill is not arbitrary. But what does the number say? For $x^5 - 2$ it says $20$. *Twenty of what?*

Up to the end of this chapter let $f$ be a polynomial with rational coefficients, of degree $n \ge 1$ and with $n$ different roots. Number the roots $a_1, \dots, a_n$. Between them there are equations with rational coefficients. For instance the sum is always known: it is minus the coefficient of $x^{n-1}$, divided by the leading coefficient. For the roots of $x^4 - 2$ one can number so that $a_1 + a_3 = 0$. Some other numberings destroy this equation. Say that a numbering *obeys* if all rational equations that hold for the first numbering are still true.

:::try obey
Let $N$ be the price of all roots of $f$ over $\mathbb{Q}$. Show that exactly $N$ of the $n!$ numberings obey.
+++ A hint
Replace all roots by a single key $d$. Its polynomial $h$ has $N$ roots.
+++ Another hint
Write $a_i = u_i(d)$ and $d = v(a_1, \dots, a_n)$ with rational polynomials. What happens if one puts another root $d'$ of $h$ into the $u_i$?
+++ Ours
Let $d$ be one key for all roots. Its price is $N$, so it is a root of an irreducible $h$ of degree $N$, and $h$ has $N$ different roots. Let $a_i = u_i(d)$ and $d = v(a_1, \dots, a_n)$.

*Each root $d'$ of $h$ gives a numbering that obeys.* Put $a_i' = u_i(d')$. All equations between the $a_i$ are equations for $d$, and by the twins they are true for $d'$. So $f(a_i') = 0$. The $a_i'$ are different, for if $a_i' = a_j'$, then going back from $d'$ to $d$ we would have $a_i = a_j$. So they are the roots of $f$ in another numbering, and it obeys.

*Different $d'$ give different numberings*, since $d' = v(a_1', \dots, a_n')$: this too is an equation that $d$ satisfies.

*There are no others.* If $a_1', \dots, a_n'$ obey, put $d' = v(a_1', \dots, a_n')$. The equation $h(v(a_1, \dots, a_n)) = 0$ is true for them, so $d'$ is a root of $h$. The equations $a_i = u_i(v(a_1, \dots, a_n))$ are true for them, so $a_i' = u_i(d')$.
:::

:::law The bill
Let $f$ be a polynomial with rational coefficients and $n$ different roots, numbered in some way. The price of all roots over $\mathbb{Q}$ is the number of ways to number them such that all rational equations between them stay true.
:::

*One pays for what cannot be told apart.* Some rational equations between the roots, such as the one for their sum, stay true in every numbering. If all of them do, all numberings obey, and the full price $n!$ is due. This happens [for $x^5 - x - 1$](A:fld.equation.eg-all-permutations). An equation that is false in some other numbering makes the bill smaller. Two roots of $x^4 - 2$ whose sum is $0$ leave only $8$ of $24$ numberings.

:::read R:dev.fld.adjoin.all-roots.numberings-that-obey | What do all the roots cost together?
The same count from another side: calculate with all roots at once in a ring in which nothing is lost, and see how equations make a field of it.
:::

:::answer 2
**What does it cost to give a polynomial a root?** Can a root be cheap, and all together expensive? Can it be the other way round? Give an example, or a reason.
:::

# Everything for two
@ What do all roots of all real equations cost?

Begin with the real numbers instead of the rational ones. Then much is free already. Every polynomial of odd degree has a real root, since it is negative far out on the one side and positive on the other, and it is continuous. So one root of $x^5 - x - 1$ costs nothing. But $x^2 + 1$ costs $2$, and one gets the complex numbers.

Then there is $x^4 + 1$. Is it time to pay again? And there are infinitely many equations of degree $6$, $8$, $10$. It is a strange fact that not a single one costs anything more. *With one root of $x^2 + 1$ all real equations have all their roots.*

One can see it for small degrees. Every complex number has a square root: for $z = r(\cos\alpha + i\sin\alpha)$ take $\sqrt r\,(\cos\frac\alpha2 + i\sin\frac\alpha2)$. So every quadratic equation is settled, also with complex coefficients. A real polynomial of degree $6$ is harder. We do not know yet that even one of its roots is a complex number.

But roots can be made to order, and so there is a field that contains $\mathbb{C}$ and in which our $f$ is a real number times the product of the factors $x - a_1, \dots, x - a_6$. The $a_i$ are made of letters. They have no place in the plane, not yet. Still one can calculate with them. There are $15$ sums $a_i + a_j$ with $i < j$, if we count one for each pair, and $15$ is *odd*.

:::try fifteen
Take the product of the $15$ factors $x - (a_i + a_j)$, one for each pair $i < j$, even if some of the sums are equal. Show that this polynomial has real coefficients. So what do we know about one of these sums?
+++ A hint
What happens to this polynomial if one numbers the $a_i$ in another way? You may let $f$ have the leading coefficient $1$.
+++ Ours
Divide $f$ by its leading coefficient. Then put letters $t_1, \dots, t_6$ in place of the $a_i$. Now the coefficients of the product are polynomials in the $t_i$ with *integer* coefficients, and they stay the same if one exchanges the $t_i$. Every such polynomial can be [written as a polynomial with integer coefficients in the elementary symmetric ones](A:fld.equation.symmetric). If one puts in the $a_i$ again, the elementary symmetric polynomials become, up to signs, the coefficients of $f$, and these are real. So the coefficients of the product are real. The polynomial has the odd degree $15$. So it has a real root, and this root is one of the $a_i + a_j$. So the sum of two numbers that nobody has seen is a real number.
:::

:::try realpair
With the sum alone we do not have $a_i$ and $a_j$. We need the product too. Show that for each real $k$ some number $a_i + a_j + k\,a_ia_j$ is real, and find a pair for which sum and product are both real. Then finish the proof for degree $6$.
+++ A hint
There are only $15$ pairs, and infinitely many $k$.
+++ Ours
The product of the $15$ factors $x - (a_i + a_j + k\,a_ia_j)$ has real coefficients for the same reason, now with polynomials in the $t_i$ whose coefficients are real, since $k$ is real. Its degree is $15$. So for each $k$ a pair gives a real number. As there are only $15$ pairs, some pair does it for two different numbers $k$ and $k'$. The difference $(k - k')\,a_ia_j$ is real, so the product is real, and so is the sum.

So $a_i$ and $a_j$ are the roots of a quadratic polynomial with real coefficients. These roots are complex numbers. So a root of $f$ is a complex number.
:::

For degree $4$ there are $6$ pairs, and $6$ is not odd. But it is less even than $4$. The number $4$ can be halved twice, $6$ only once.

:::piece halve
:::

*Choose a degree, and form pairs again and again.* Watch the number of twos.

:::try twos
Let $n = 2^km$ with odd $m$ and $k \ge 1$. Show that $\frac{n(n-1)}2$ contains exactly one factor $2$ less than $n$. Prove with it that every real polynomial that is not constant has a complex root.
+++ A hint
Use induction on $k$. For $k = 0$ the degree is odd.
+++ Another hint
Now the $a_i + a_j + c\,a_ia_j$ are perhaps only complex numbers. Is it a problem?
+++ Ours
$\frac{n(n-1)}2 = 2^{k-1}m(n-1)$, and $m$ and $n - 1$ are odd.

For $k = 0$ there is a real root. Let $k \ge 1$, and let the claim be true for all degrees with fewer factors $2$. Let $f$ have the leading coefficient $1$. For each real $c$ the product of the factors $x - (a_i + a_j + c\,a_ia_j)$, one for each pair $i < j$, is a real polynomial and has the degree $\frac{n(n-1)}2$. So one of these numbers is complex. As before some pair does it for two different $c$. So $a_i + a_j$ and $a_ia_j$ are complex numbers, and $a_i, a_j$ are the roots of a quadratic polynomial with complex coefficients. Its roots are complex.
:::

:::law Everything for two
Every polynomial with complex coefficients that is not constant has a root in $\mathbb{C}$. So with one root of $x^2 + 1$ one has, over $\mathbb{R}$, all roots of all these polynomials, and the price is $2$.
:::

:::try complextoo
We have it for real polynomials. What about complex ones?
+++ A hint
Multiply $f$ by the polynomial with the conjugate coefficients.
+++ Ours
Let $\bar f$ have the conjugate coefficients. The coefficients of $f\bar f$ do not change if one conjugates them. So they are real, and $f\bar f$ has a complex root $z$. If $f(z) = 0$, we are done. Otherwise $\bar f(z) = 0$. Conjugating the whole equation gives $f(\bar z) = 0$.
:::

Pierre-Simon Laplace gave a proof of this kind in 1795. In those days [it had a gap](https://en.wikipedia.org/wiki/Fundamental_theorem_of_algebra): it calculated with the roots of $f$ before anybody had shown that there are such things. With roots made to order nothing has to be found in advance. *One calculates with things that one has ordered, and at the end they turn out to be old acquaintances.*

Could everything cost $3$ in some other world, or $10$? No. If over some field all roots of all polynomials that are not constant together have a finite price, then it is $1$ or $2$, and in the second case one root of $x^2 + 1$ is all that one has to buy. Emil Artin and Otto Schreier proved this in 1926 and 1927 ([a proof](https://kconrad.math.uconn.edu/blurbs/galoistheory/artinschreier.pdf)).

:::read R:dev.ana.complex.fundamental-algebra.unseen-roots | Why does one square root pay for all real equations?
The same idea at a single equation, $x^4 + x + 1 = 0$: one finds the sum of two roots before one knows whether there are any, and then the roots themselves.
:::

# No last purchase
@ Can one buy everything if one begins with the rational numbers?

Over $\mathbb{R}$ one purchase was enough for ever. Over $\mathbb{Q}$ one can already see that it is not. But could a clever set of ten or a hundred roots be enough?

:::try everydegree
Show that $x^n - 2$ is irreducible over $\mathbb{Q}$ for every $n \ge 1$. So why is no finite number of purchases enough?
+++ A hint
Let $g$ be a factor of degree $k \ge 1$ with rational coefficients and with leading coefficient $1$. What is the absolute value of its constant term?
+++ Another hint
All complex roots of $x^n - 2$ have the absolute value $\sqrt[n]2$.
+++ Ours
Let $g$ be a rational factor of degree $k \ge 1$ with leading coefficient $1$. The constant term of $g$ is, up to sign, the product of $k$ roots of $x^n - 2$. Each has the absolute value $2^{1/n}$. So $2^{k/n}$ is a rational number $\frac uv$, and $u^n = 2^kv^n$. Count the factors $2$ on both sides: on the left there is a multiple of $n$, on the right $k$ more than a multiple of $n$. So $n$ divides $k$. As $1 \le k \le n$, we have $k = n$, and the factor is everything.

Suppose that finitely many purchases of total price $N$ bring a root of every rational polynomial that is not constant. Among them is a root of $x^{N+1} - 2$. Its price $N + 1$ would divide $N$.
:::

The purchases need not even be large. Take only square roots: $\sqrt2$, $\sqrt3$, $\sqrt5$, $\sqrt7$, and so on. Is one of them free, sooner or later?

:::try primes
Let $q_1, \dots, q_k$ be different primes and $K_k = \mathbb{Q}(\sqrt{q_1}, \dots, \sqrt{q_k})$. Show: if a whole number $m > 0$ has its square root in $K_k$, then $m$ is a square times a product of some of the $q_i$. So each new prime doubles the price, and it never ends.
+++ A hint
Induction on $k$. Write $\sqrt m = u + v\sqrt{q_k}$ with $u$ and $v$ in $K_{k-1}$, and square.
+++ Ours
For $k = 0$ the claim says that $\sqrt m$ is rational only if $m$ is a square. Let it be true for $k - 1$ primes. Put $q = q_k$. Then $\sqrt q$ is not in $K_{k-1}$, since $q$ is not a square times a product of other primes.

Let $\sqrt m = u + v\sqrt q$ with $u, v$ in $K_{k-1}$. Then $m = u^2 + qv^2 + 2uv\sqrt q$. As $\sqrt q$ is not in $K_{k-1}$, we have $uv = 0$. If $v = 0$, then $\sqrt m = u$ is in $K_{k-1}$, and $m$ has the claimed form. If $u = 0$, then $\sqrt{mq} = vq$ is in $K_{k-1}$. So $mq$ is a square times a product of some of $q_1, \dots, q_{k-1}$. Multiply by $q$ and divide by the square $q^2$: $m$ is a square times such a product times $q$.

So the square root of a new prime is never there already, and it costs $2$ each time. The price of $k$ of them is $2^k$.
:::

The products of these roots are then a basis. So $1, \sqrt2, \sqrt3, \sqrt5, \sqrt6, \sqrt7, \sqrt{10}, \sqrt{11}, \dots$, all roots of numbers without a square factor, satisfy no equation of the form "rational number times root plus … equals $0$", except the trivial one. A sum such as $\sqrt2 + \sqrt3 - \sqrt5 - \sqrt7 + \sqrt{11}$ is never a fraction.

## A shopping list

Nobody can buy everything in finitely many steps. But one can write a list on which everything stands. For a polynomial with integer coefficients that is not constant add up the degree and the absolute values of all coefficients. Call this its *size*. For each size there are only finitely many polynomials, and each has only finitely many roots. So go through the sizes one after the other.

:::piece map
:::

*Increase the size, and pull the ring to a number.* What stands next to $0$, and next to $1$? Later numbers come nearer and nearer to them, and each has come with a larger size. (For each number the picture shows an irreducible polynomial, whose degree is the price. The number may have come before with another polynomial of a smaller size. For example, the roots of $x^4 + x^3 + x^2 + x + 1$, which has the size $9$, came already with $x^5 - 1$, which has the size $7$.)

:::try list
Every number that has a price over $\mathbb{Q}$ is on this list. Show with the list that there are real numbers that have no price at all.
+++ A hint
Given any list $x_1, x_2, \dots$ of real numbers, find a number that is not on it. Intervals help.
+++ Ours
A number with a price is a root of a rational polynomial that is not constant. Multiply this by a positive integer such that all coefficients become integers. So each number with a price is on the list.

Let $x_1, x_2, x_3, \dots$ be the real numbers of the list. Choose a closed interval of length greater than $0$ that does not contain $x_1$. In it choose a smaller one that does not contain $x_2$, in this one a third that does not contain $x_3$, and so on. There is a number that lies in all these intervals. It is none of the $x_i$.
:::

Such a number is a root of no rational polynomial except $0$. It cannot be bought at any price. The proof finds a number that nobody had asked about, and the numbers without a price are even [far more than the others](A:set.size.algebraic). For a number that one already has it is much harder to show it. [For $\pi$](A:nt.transc.values) it was a famous result.

## One round

Suppose that somebody goes through the whole list and buys *one root of each polynomial* on it. Just one, and nobody asks which. For $x^3 - 2$ perhaps the real one, for $x^2 + 1$ perhaps $-i$. Afterwards there are new numbers, and new polynomials that have these numbers as coefficients. It looks as if a second round were necessary, and a third.

:::try oneround
Let $L$ be a field of complex numbers that all have a price over $\mathbb{Q}$. Suppose that $L$ contains at least one root of each rational polynomial that is not constant. Show that $L$ contains *all* roots of each such polynomial.
+++ A hint
Buy all roots of $f$ with a single key $d$. You do not know whether $d$ is in $L$. But what do you know about its polynomial?
+++ Ours
Let $a_1, \dots, a_n$ be the roots of $f$, let $d$ be one key for all of them, and let $h$ be the irreducible polynomial of $d$. Then $a_i = u_i(d)$ with rational polynomials $u_i$.

$L$ contains a root of $h$, perhaps not $d$, but a twin $d'$. The numbers $u_i(d')$ are in $L$. Let us write $f(x) = c\,(x - u_1(d)) \cdots (x - u_n(d))$. This is an equation for each coefficient, and it is true for $d'$ as well. So the $u_i(d')$ are all roots of $f$.
:::

:::try secondround
Show that a second round brings nothing new: each polynomial with coefficients in $L$ that is not constant has all its roots in $L$.
+++ A hint
A polynomial has only finitely many coefficients.
+++ Ours
Let $b$ be a complex root of such a polynomial. Its coefficients can be bought over $\mathbb{Q}$ at a finite price, and then $b$ at a finite price too. So $\mathbb{Q}(b)$ has finite dimension over $\mathbb{Q}$, the powers $1, b, b^2, \dots$ are not independent, and $b$ is a root of a rational polynomial other than $0$. By the last task $b$ is in $L$.
:::

:::law One round is enough
If one buys one root of each rational polynomial that is not constant, whichever one gets, then one has all roots of all these polynomials, and also of all polynomials with the new coefficients that are not constant.
:::

Everybody who goes round will bring home the same thing: all numbers with a price, and no others. It is called the field of algebraic numbers. [Over every field](A:fld.adjoin.one-root-each) the same is true, although one key is not always enough there. (Take the field with two elements, two letters $u$ and $v$, and for $K$ all fractions of polynomials in $u^2$ and $v^2$. The roots of $(x^2 - u^2)(x^2 - v^2)$ are $u$ and $v$. Together they cost $4$, for $1, u, v, uv$ are independent over $K$: after multiplying by a common denominator, the four terms differ in whether the exponents of $u$ and of $v$ are even or odd. But the square of every number in $K(u, v)$ lies in $K$. So one key costs at most $2$.) *The infinite bill is paid with one coin for each equation.*

# What the bill does not say
@ What does one not learn from the price?

*Not where a number lies.* If its display were long enough for all fractions, the calculator with the key $\times \sqrt2$ would come as near to $\sqrt3$ as one likes, and it never arrives. (The keys $+\,1$ and $1 \div$ alone reach every positive fraction, by the algorithm of Euclid read backwards.) Whoever knows only equations with rational coefficients does not know whether $\sqrt2$ is larger or smaller than $0$. Compare
$$\sqrt{10} + \sqrt{11} \quad\text{and}\quad \sqrt5 + \sqrt{18} .$$
That they are different one knows at once, without any decimals: $\sqrt{10}$, $\sqrt{11}$, $\sqrt5$ and $3\sqrt2$ are independent. Which one is larger? The decimals are $6.4789\dots$ and $6.4787\dots$. One can also square, since all these numbers are positive. Then the first sum is larger exactly if $\sqrt{110} > 1 + \sqrt{90}$, that is, if $19 > 2\sqrt{90}$, that is, if $361 > 360$. For the first question equations are enough. For the second one must also know which numbers are positive.

*Not whether a number can be drawn.* Begin with rational points. Each step with ruler and compass solves equations of degree $1$ or $2$. So for each drawing all its coordinates lie together in one field whose price is $2^k$ for some $k$, and the price of each of them divides $2^k$. But a price $2^k$ is not enough. The polynomial $x^4 - x - 1$ is $-1$ at $1$ and $13$ at $2$, so it has a real root between them. The largest of its real roots has the price $4$ and cannot be drawn. [A cubic polynomial tells it](R:dev.fld.reach.quartic-test.two-ladders), here $y^3 + 4y - 1$. It has no rational root, for $1$ and $-1$ are none.

Why is the price $4$? A rational root of $x^4 - x - 1$ could only be $1$ or $-1$, and these are none. If the polynomial were $(x^2 - sx + u)(x^2 + sx + v)$ with rational numbers, then $u + v = s^2$, $s(v - u) = 1$ and $uv = -1$. For $y = u + v$ this gives $y^2 + 4 = (v - u)^2 = \frac1y$, so $y$ would be a rational root of the cubic.

What counts is the price of all roots of the irreducible polynomial together. A real number with a price can be drawn [exactly if all roots of its irreducible polynomial together cost a power of $2$](A:fld.reach.galois-criterion). The cubic is irreducible, so one root costs $3$. For real $y$ the values of $y^3 + 4y - 1$ grow all the time. So there is only one real root. Buy it, and all numbers are still real, so the two other roots cost $2$ more. So all roots of the cubic cost $6$. From this one finds that all roots of $x^4 - x - 1$ [cost $24$](R:dev.fld.inverse-galois.resolvent.three-colours).

*Not much, if one cannot divide.* Modulo $8$ the equation $x^2 = 1$ has the four roots $1, 3, 5, 7$.

*Not much, if the order of the factors matters.* There are numbers of this kind, the quaternions $a + bi + cj + dk$ with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$ and $ki = j = -ik$. There one can divide. For $q = a + bi + cj + dk$ let $\bar q = a - bi - cj - dk$. In $q\bar q$ and in $\bar qq$ the mixed products cancel, and both are the real number $a^2 + b^2 + c^2 + d^2$. For $q \ne 0$ it is positive. If one divides $\bar q$ by it, one gets the inverse of $q$, on both sides. All the same:

:::try quaternions
Show that $x^2 + 1$ has infinitely many roots among the quaternions. Which step of "a polynomial of degree $n$ has at most $n$ roots" fails?
+++ A hint
Square $bi + cj + dk$.
+++ Ours
In the square of $bi + cj + dk$ the mixed products cancel, since $ij = -ji$ and so on. What is left is $-(b^2 + c^2 + d^2)$. So every point of the sphere $b^2 + c^2 + d^2 = 1$ is a root.

The usual proof puts a second root into $f(x) = (x - a)g(x)$ and says: the product is $0$, so one factor is $0$. One can put $j$ into a polynomial whose coefficients stand on the left: $\sum c_kx^k$ becomes $\sum c_kj^k$. But to show that the value of a product is the product of the values, one moves the powers of $j$ past the coefficients of the second factor. Here $ji \ne ij$, and this step fails. From $x^2 + 1 = (x - i)(x + i)$ one would get $(j - i)(j + i) = j^2 + ji - ij - i^2 = -2k$ for $x = j$, and not $j^2 + 1 = 0$. So here the product of the polynomials says nothing about the product of the values.
:::

So the proofs above used both: that one can divide, and that the order does not matter.

*Not how hard it is to see the discount.* For a bill one must know which equations hold between the roots, and they do not announce themselves. Who sees at $x^4 - 4x^2 + 2$ that all roots come with one, and at $x^4 - 4x^2 + 1$ that they do too, but with other equations?

:::try nested
For rational $a$ and $c$ let $x^4 - 2ax^2 + c$ be irreducible over $\mathbb{Q}$. What do all four roots cost? Show that the price is $4$ if $c$ is a square or if $c(a^2 - c)$ is a square, and $8$ otherwise. Which of these cases are $x^4 - 4x^2 + 1$, $x^4 - 4x^2 + 2$ and $x^4 - 2x^2 - 1$?
+++ A hint
The roots are $\pm r$ and $\pm s$ with $r^2, s^2 = a \pm \sqrt{a^2 - c}$. What is $rs$?
+++ Another hint
Over $\mathbb{Q}(r)$ one has $\sqrt{a^2 - c}$. When is $s$, that is $rs$, already there? If $\sqrt c = u + vr$ with $u$, $v$ in $\mathbb{Q}(\sqrt{a^2-c})$, square it.
+++ Ours
We have $r^2s^2 = a^2 - (a^2 - c) = c$. So $rs = \pm\sqrt c$, and after $r$ one needs only $\sqrt c$. The price is $4$ if $\sqrt c$ is in $\mathbb{Q}(r)$, and $8$ if not.

Put $e = \sqrt{a^2 - c} = \pm(r^2 - a)$ and $E = \mathbb{Q}(e)$. As $x^4 - 2ax^2 + c$ is irreducible, $r$ costs $4$, so $e$ costs $2$ and then $r$ costs $2$ over $E$.

*If $c$ is a square*, then $\sqrt c$ is rational. *If $c(a^2 - c)$ is a square*, then $\sqrt c$ is a rational number divided by $e$. In both cases the price is $4$.

*Conversely* let $\sqrt c = u + vr$ with $u$, $v$ in $E$. Then $c = u^2 + v^2r^2 + 2uvr$, and $uv = 0$. If $v = 0$, then $\sqrt c = u$ is in $E$, so $\sqrt c = y + ze$ with rational $y$ and $z$, and in the same way $yz = 0$. So $c$ is a square, or $c = z^2(a^2 - c)$, and then $c(a^2 - c)$ is a square. If $u = 0$, then $c = v^2r^2$ with $v$ in $E$. The twins $e \mapsto -e$ turn $r^2$ into $s^2$ and $v$ into some $v'$. Multiply $c = v^2r^2$ and $c = v'^2s^2$: we get $c^2 = (vv')^2c$. So $c = (vv')^2$, and $vv'$ does not change if one exchanges $e$ and $-e$, so it is rational. So $c$ is a square.

For $x^4 - 4x^2 + 1$ we have $a = 2$, $c = 1$, a square: the price is $4$, and $s = \pm\frac1r$. For $x^4 - 4x^2 + 2$ we have $c(a^2 - c) = 2 \cdot 2$, a square: the price is $4$ as well. For $x^4 - 2x^2 - 1$ we have $a = 1$, $c = -1$, and $c(a^2 - c) = -2$. The price is $8$. (Two roots are real there, and two are not.)

All three are irreducible. With $y = x^2$ they become quadratic polynomials with the roots $2 \pm \sqrt3$, $2 \pm \sqrt2$ and $1 \pm \sqrt2$. So $r^2$ costs $2$, and $r$ costs $2$ more unless $r^2$ is a square in its field. If $r^2 = (u + ve)^2$ with rational $u$, $v$, then $r^2s^2 = (u^2 - v^2e^2)^2$ would make $c$ a square. This leaves only the first one, with $c = 1$: there $r = u + v\sqrt3$ with $u^2 + 3v^2 = 2$ and $2uv = 1$. So $4u^4 - 8u^2 + 3 = 0$ and $u^2 = \frac32$ or $\frac12$, and no rational number has such a square.
:::

## Your own purchases

Here nobody says which key to use.

:::try shapes
**Shapes.** Which of these ratios $1 : r$ allow one to cut a square into finitely many such rectangles, with sides parallel to those of the square: $r = 3 + \sqrt2$, $r = \sqrt7$, $r = 1 + \sqrt3$, $r = \frac{7 + \sqrt5}2$, $r = \pi$? Give a plan or a reason for each. And can a rectangle with the sides $1$ and $2$ be cut into golden rectangles?
+++ A hint
What do you need to know about $\pi$? You may choose what the hat makes of it.
+++ Ours
*$3 + \sqrt2$*: the equation is $x^2 - 6x + 7$, and the twin $3 - \sqrt2$ is positive. In a strip of height $1$ and length $6$ there is one lying rectangle and beside it seven standing ones. Six strips make a square of $48$ rectangles.

*$\sqrt7$*: the twin is $-\sqrt7$. It is impossible. *$1 + \sqrt3$*: the twin $1 - \sqrt3$ is negative. Impossible.

*$\frac{7 + \sqrt5}2$*: the equation is $x^2 - 7x + 11$, and the twin is positive. In a strip of length $7$ there are one lying and eleven standing rectangles.

*$\pi$*: as $\pi$ is not a root of any rational polynomial except $0$, one can replace it in every fraction $\frac{g(\pi)}{h(\pi)}$ with rational polynomials by $-\pi$, and no equation is destroyed. This is a hat on $\mathbb{Q}(\pi)$ that keeps sums and products, fixes $1$ and makes $\pi$ negative. The proof for the sheets of paper uses nothing else. So it is impossible.

*Golden rectangles in $1 \times 2$*: if it were possible, put two such rectangles together to a square of side $2$. Its size does not matter, so a square could be cut into golden rectangles. But the twin of the golden ratio is negative.
:::

:::try threeandthree
**Three and three.** Two numbers have the price $3$ over $\mathbb{Q}$. What can they cost together? Give an example for each possible answer, with proof.
+++ A hint
Over the field of the first number the polynomial of the second one is still a polynomial of degree $3$.
+++ Another hint
For the largest price try $\sqrt[3]2$ and $\sqrt[3]3$. The numbers that one gets from $\sqrt[3]2$ and a third root of one $\omega$ have a map that sends $\sqrt[3]2$ to $\omega\sqrt[3]2$ and fixes $\omega$.
+++ Ours
Over $\mathbb{Q}(a)$ the number $b$ costs $1$, $2$ or $3$, the degree of its factor. So the answer is $3$, $6$ or $9$.

*Three:* $c = \sqrt[3]2$ and $c^2$. As $c = \frac{(c^2)^2}2$, each of them brings the other. So both have the price $3$, and together they cost $3$. *Six:* $c$ and $\omega c$, with $\omega = \frac{-1 + \sqrt{-3}}2$. As $c$ is real and $\omega c$ is not, the second is not free. It is a root of $\frac{x^3 - 2}{x - c}$, a polynomial of degree $2$, so it costs $2$.

*Nine:* $c$ and $b = \sqrt[3]3$. If $x^3 - 3$ were reducible over $\mathbb{Q}(c)$, it would have a factor of degree $1$ and so a root there. All numbers of $\mathbb{Q}(c)$ are real, so this root would be $b = p + qc + rc^2$ with rational $p, q, r$. The numbers $c$ and $\omega$ cost $6$ together, so $x^3 - 2$ is irreducible over $\mathbb{Q}(\omega)$. By the twins over $\mathbb{Q}(\omega)$ there is a map that keeps sums and products, fixes $\omega$ and sends $c$ to $\omega c$. It sends $b$ to a cube root of $3$, that is, to $\omega^jb$ with $j = 0$, $1$ or $2$. So
$$p + q\omega c + r\omega^2c^2 = \omega^j(p + qc + rc^2) .$$
The forms over $\mathbb{Q}(\omega)$ are unique. So $p(1 - \omega^j) = 0$, $q(\omega - \omega^j) = 0$ and $r(\omega^2 - \omega^j) = 0$, and only one of $p, q, r$ is not $0$. So $3 = p^3$ or $3 = 2q^3$ or $3 = 4r^3$. Count the factors $3$ in the fractions: on the right there is a multiple of three, on the left one. That is impossible.
:::

:::try cubesmod
**Cubes modulo a prime.** Let $p$ be a prime other than $3$. What does it cost that *every* number modulo $p$ has at least one cube root? Begin with $p = 5$ and $p = 7$.
+++ A hint
When do two numbers modulo $p$ have the same cube?
+++ Another hint
For $p = 7$ sort the six numbers $1, \dots, 6$ into three pairs, so that numbers in one pair differ by a cube as a factor.
+++ Ours
Two numbers $x, y \ne 0$ have the same cube exactly if $z = x/y$ satisfies $z^3 = 1$. Apart from $z = 1$ these are the roots of $z^2 + z + 1$.

*If no $z \ne 1$ with $z^3 = 1$ exists*, different numbers have different cubes. So each number is a cube, and the price is $1$. For $p = 5$ the cubes of $1, 2, 3, 4$ are $1, 3, 2, 4$. For $p = 2$ there is nothing to do.

*If there is one, $\omega$*, then also $\omega^2 \ne \omega$, and each cube other than $0$ is the cube of three numbers. So a third of the numbers $1, \dots, p-1$ are cubes. Let $d$ be no cube. (The number $0$ has a cube root, $0$. From here on we speak of numbers other than $0$.) Then $x^3 - d$ has no root, and as its degree is $3$, it is irreducible. A root $a$ costs $3$. The cubes, $d$ times the cubes and $d^2$ times the cubes are three sets of equal size. The first two have nothing in common, and neither have the last two. If the first and the third had something in common, $d^2$ would be a cube, and with it $d = d^3/d^2$. So together they are all numbers other than $0$. Each of them has a cube root now: $x$, $ax$ or $a^2x$. So the price is $3$, for all of them together. For $p = 7$ the cubes are $1$ and $6$, and $0$.

Whoever wants *all three* cube roots of each number other than $0$ needs $\omega$ too. In the second case it is there already. In the first case it costs $2$.

(One can say when which case happens. The numbers $1, \dots, p - 1$ fall into sets $\{x, \omega x, \omega^2x\}$ in the second case, so $3$ divides $p - 1$. And if $3$ divides $p - 1$, then there are at most $\frac{p-1}3$ roots of $x^{(p-1)/3} = 1$. So take some $y$ among $1, \dots, p - 1$ that is none. By Fermat's theorem $z = y^{(p-1)/3}$ has $z^3 = 1$ and $z \ne 1$.)
:::

:::try fairchoice
**The unlucky buyer.** Somebody buys one root of each of the polynomials $x^2 - 2$, $x^4 - 2$, $x^8 - 2$, and so on, and takes always the root that the seller likes. Must they in the end own $i$? And if they buy one root of each polynomial $x^n - 2$ with $n \ge 1$, must they own all roots of $x^3 - 2$?
+++ A hint
The seller wants to give as little as possible. Are there roots that lie together in a field without $i$?
+++ Ours
No, in both cases. The seller always hands out the positive real root $\sqrt[n]2$. All these numbers are real. So all numbers that one gets by calculating with them are real, and neither $i$ nor the two other cube roots of $2$ are among them.

This does not contradict the round through all equations. There the buyer also has a root of $x^2 + 1$, and a root of the polynomial that belongs to a single key for all roots of $x^3 - 2$. A few equations can be served badly. *All* of them cannot.
:::

## Still open

One can decide whether two sums of square roots of whole numbers are equal, since the roots of different numbers without square factors are independent. To decide which one is *larger*, one can calculate both with more and more decimals until the difference shows. Nobody knows whether the number of decimals that this method needs for different sums is always bounded by a fixed power of the length of the input. If it is, there is a procedure whose time is bounded in the same way. Whether there is such a procedure at all, in this way or in another, is [a well-known open problem](https://arxiv.org/abs/2312.02057). Friedrich Eisenbrand, Matthieu Haeberle and Neta Singer gave a new bound for the smallest possible distance in 2023, but it does not settle the question.

:::answer 3
**What does it cost to give a polynomial a root?** What is a price, what does one get for it, and when does one pay less than expected?
:::

:::ours
**Our answer.** The price is a degree, that of the irreducible factor whose root one takes. For $n$ one gets a world in which each number is described by $n$ numbers of the old one. If no such root is known, one makes it from a letter. And one does not learn *which* root one has, for all roots of an irreducible polynomial satisfy the same equations with coefficients in the old world. This is no weakness. Because of it a square cannot be cut into finitely many sheets of paper.

One pays less if the roots know something about one another. If two prices have no common divisor greater than $1$, there is no discount. Otherwise help is possible, and then it is mutual: if two polynomials are irreducible over the same field, then over the field with a root of the first one the second falls into as many different pieces as the first one does over the field with a root of the second. The price of all roots of one equation of degree $n$ divides $n!$. Over $\mathbb{Q}$, number the different roots. Then the price is the number of numberings in which all rational equations between the roots stay true. An equation that some numbering destroys is a discount.

What everything costs depends on where one begins. Modulo a prime number one root of one irreducible polynomial of degree $n$ brings all roots of every irreducible polynomial of degree $n$. Over the real numbers a single root of $x^2 + 1$ pays for everything, and one proves it with roots that one has ordered without knowing where they lie. Over the rational numbers no finite price is enough. But one root of each rational polynomial that is not constant is, whichever one gets. For all roots of one equation hang on a single key, and every twin of this key opens the same door.
:::

:::found
- The price of a root, and a field in which the root exists although nobody has seen it
- Why equations over the old field cannot tell twins apart, and what this has to do with sheets of paper
- Mutual help between two equations, read from a table of pairs
- The bill for all roots over $\mathbb{Q}$, as a number of numberings of the different roots
- A proof that every real polynomial that is not constant has a complex root
- All algebraic numbers, bought in one round
:::
