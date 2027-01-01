title: No slope
question: What does it mean that a derivative is zero?
design: separable
needs: derivatives of polynomials and fractions, product rule; calculating with remainders modulo a prime; fields, minimal polynomials, dimension of a vector space; greatest common divisors of polynomials
colour: #7d3a5c
form: chapters

# Thirteen boxes
@ What does differentiating destroy?

Thirteen boxes stand in a row, numbered from $0$ to $12$. In each lies a remainder modulo $5$. A move goes like this: multiply what lies in each box by the number of the box, calculate modulo $5$, and put the result into the box on the left. What lay in box $0$ is thrown away.

Sooner or later all boxes are empty, since everything moves to the left. Suppose that the row were longer, with a hundred boxes. Would it take longer? Guess before you try.

:::piece boxes
:::

*Press a box to change its number, and move.* Then try another prime. How many moves are enough for any row?

After thirteen moves everything would be gone in any case. With the primes here it never takes so long. And if all boxes are full at the beginning, the first move does not only empty the last one. Some others are empty too, and nobody has emptied them on purpose.

Write what lies in box $n$ in front of $x^n$, and add everything up. Then the boxes are a polynomial, and the move is the one that turns $cx^n$ into $ncx^{n-1}$. *It is differentiating.*

:::answer 0
**What does it mean that a derivative is zero?** Think of a function on the real line whose slope is $0$ everywhere. What do you know about it?
:::

A real function whose slope is $0$ at each point of an interval stands still. It is constant there. But modulo $5$ the polynomial $x^5$ has the derivative $5x^4 = 0$, and it is not constant. Here something moves, and the derivative does not notice it.

In this kind of arithmetic there are no limits and no smooth graphs. The derivative is defined by the rule $x^n \mapsto nx^{n-1}$, and all that one needs of it is still true: the rules for sums and products, and for fractions
$$\left(\frac fh\right)' = \frac{f'h - fh'}{h^2} .$$

:::try nought
Let $p$ be a prime and $f$ a polynomial whose coefficients are remainders modulo $p$. Show that $f' = 0$ exactly if only exponents occur in $f$ that are divisible by $p$. Then show that such an $f$ is the $p$th power of a polynomial.
+++ A hint
What is $(g + h)^p$ modulo $p$?
+++ Ours
In $f'$ the coefficient $c_n$ of $x^n$ becomes $nc_n$, in front of $x^{n-1}$. This is $0$ modulo $p$ exactly if $c_n = 0$ or $p$ divides $n$.

Modulo $p$ we have $(g + h)^p = g^p + h^p$, since the numbers $\binom pi$ with $0 < i < p$ are divisible by $p$. And $c^p = c$ for each remainder $c$. So
$$c_0 + c_px^p + c_{2p}x^{2p} + \dots = (c_0 + c_px + c_{2p}x^2 + \dots)^p .$$
:::

:::try fivemoves
Show that $p$ moves empty all boxes, whatever lies in them and however many there are.
+++ A hint
What has become of $x^n$ after $p$ moves?
+++ Ours
After $p$ moves $x^n$ has become $n(n-1)(n-2) \cdots (n-p+1)\,x^{n-p}$. Of $p$ consecutive whole numbers one is divisible by $p$. So the coefficient is $0$ modulo $p$. For $n < p$ the factor $0$ occurs itself.
:::

Write $D$ for differentiating, and $D^p$ for doing it $p$ times. Then $D^p = 0$ on all polynomials modulo $p$. Over the rational numbers no single number of moves is enough for all polynomials: $x^n$ needs $n + 1$ of them.

What about the way back? Over the rational numbers each polynomial is the derivative of another one.

:::try wayback
Which polynomials modulo $p$ are derivatives of polynomials? Show that $f$ is one exactly if $D^{p-1}f = 0$.
+++ A hint
Which boxes can never contain anything after a move?
+++ Ours
$x^{n-1}$ is the derivative of $\frac1nx^n$ if $p$ does not divide $n$. If $p$ divides $n$, then $x^{n-1}$ never occurs in a derivative. So $f$ is a derivative exactly if the coefficients in front of $x^{p-1}, x^{2p-1}, x^{3p-1}, \dots$ are $0$.

$D^{p-1}$ turns $x^m$ into $m(m-1) \cdots (m-p+2)\,x^{m-p+1}$. These are $p - 1$ consecutive numbers. None of them is divisible by $p$ exactly if the next one, $m - p + 1$, is, and so exactly for $m = p-1, 2p-1, \dots$. Different $m$ give different powers of $x$. So $D^{p-1}f = 0$ exactly if these coefficients are $0$.
:::

So $x^{p-1}$ is the first power of $x$ without an antiderivative. That is an old acquaintance. Among the fractions over the rational numbers $\frac1x$ has no antiderivative. For write such a fraction as $x^{-m}u$, where $u$ is neither $0$ nor infinite at $0$. For $m \le 0$ its derivative is not infinite at $0$. For $m > 0$ its derivative is $x^{-m-1}(xu' - mu)$, and this has at $0$ at least the power $x^2$ in the denominator. So $\frac1x$ never comes out, and in analysis one needs the logarithm there. And $x^{p-1} = x^p \cdot \frac1x$, where $x^p$ behaves like a constant.

What behaves like a constant deserves the name. Only one step so far has used more than that $p$ ones add up to $0$: that each coefficient is a $p$th power. We do not need it now. So let $K$ be any field in which $p$ ones add up to $0$, for instance the remainders modulo $p$, and let $K(x)$ be the field of all fractions of polynomials with coefficients in $K$. Call an element with the derivative $0$ a **constant of $D$**.

:::try constants
Show that the constants of $D$ in $K(x)$ are exactly the fractions in $x^p$. Show also that each element of $K(x)$ is
$$c_0 + c_1x + \dots + c_{p-1}x^{p-1}$$
with constants $c_i$, in exactly one way.
+++ A hint
Make the denominator a $p$th power.
+++ Ours
$\frac fh = \frac{fh^{p-1}}{h^p}$, and $h^p$ is a polynomial in $x^p$. So its derivative is $0$, and the derivative of the fraction is $\frac{(fh^{p-1})'}{h^p}$. It is $0$ exactly if $(fh^{p-1})' = 0$, that is, if $fh^{p-1}$ is also a polynomial in $x^p$. Conversely a fraction in $x^p$ has the derivative $0$.

For the second part it is enough to look at a polynomial, since we can divide by $h^p$. Sort its terms by the remainder of the exponent modulo $p$. The terms with the remainder $i$ are $x^i$ times a polynomial in $x^p$. If $c_0 + c_1x + \dots = 0$, multiply by a common denominator that is a polynomial in $x^p$. Then the $c_ix^i$ are polynomials whose exponents have different remainders modulo $p$. Nothing can cancel, and all are $0$.
:::

So $K(x)$ is a space of the dimension $p$ over its constants, and $D$ is a linear map in it. Over the constants of $\mathbb{Q}(x)$, which are only the numbers, the dimension is infinite. *Modulo $p$ the derivative sees less. So it has more constants, and over them $K(x)$ is a small space.*

With $p = 3$ for instance the fraction $\frac1{1+x} = \frac{(1+x)^2}{(1+x)^3} = \frac{1 + 2x + x^2}{1 + x^3}$ has the three coordinates $\frac1{1+x^3}$, $\frac2{1+x^3}$, $\frac1{1+x^3}$, and to differentiate it one only has to differentiate $1$, $x$ and $x^2$.

# Twice
@ What does a slope of zero tell at a single point?

The derivative can also be $0$ at one point only. On the real line the graph is level there. If it is on the axis at the same time, it touches the axis and does not cross it, or it crosses it very flatly. For a polynomial other than $0$ one can say it exactly: the root is then there at least twice.

:::try both
Let $f \ne 0$ be a polynomial over any field and $a$ a root of $f$. Show that $(x - a)^2$ divides $f$ exactly if $f'(a) = 0$.
+++ A hint
$f = (x - a)g$. Differentiate.
+++ Ours
$f' = g + (x - a)g'$. So $f'(a) = g(a)$. This is $0$ exactly if $x - a$ divides $g$, that is, if $(x-a)^2$ divides $f$.
:::

So a multiple root is a common root of $f$ and $f'$. And one need not know the root to find out whether there is one in *some* larger field: [divide $f$ and $f'$ by one another as with whole numbers](R:dev.ring.multiple.remove.nobody-looked) until the greatest common divisor is found. There is one exactly if this divisor is not constant. (It need not lie in the larger field that one has in mind: $(x^2+1)^2$ has multiple roots, but no real ones.)

How often does it happen? Take all polynomials $x^3 + bx + c$ modulo a prime. There are $p^2$ of them, and they fit on a board.

:::piece cusp
:::

*Press a square of the board.* It stands for $x^3 + bx + c$, and it is dark if this has a multiple root. *Count the dark ones.* What do you find for the other primes?

:::try curve
Let $p \ge 5$. Show that exactly $p$ of the $p^2$ polynomials $x^3 + bx + c$ modulo $p$ have a multiple root, in whatever larger field.
+++ A hint
The sum of the three roots is $0$. If $r$ is there twice, what is the third one?
+++ Another hint
Why is $r$ itself a remainder modulo $p$?
+++ Ours
Let $r$ be a multiple root. As the sum of the roots is $0$, the third one is $-2r$. So
$$f = (x - r)^2(x + 2r) = x^3 - 3r^2x + 2r^3 .$$
If $r = 0$, then $f = x^3$. If $r \ne 0$, then $b = -3r^2$ and $c = 2r^3$ are not $0$, since $p \ne 2, 3$, and $r = -\frac{3c}{2b}$. So $r$ is a remainder modulo $p$ in each case, and it is determined by $f$. Conversely each of the $p$ remainders $r$ gives a polynomial with a multiple root, and different $r$ give different ones.
:::

The dark squares are the points $(-3r^2, 2r^3)$. Over the real numbers this is a curve with a sharp tip, and nearly no point lies on it. Here one point in $p$ does. Is that an accident of degree $3$?

Before we count, one question has to be settled. Polynomials without a multiple root and polynomials without a square factor should be the same thing. Are they? An irreducible polynomial has no factors but constants and constant multiples of itself. Can it have a multiple root?

:::try irreducible
Let $f$ be irreducible over a field $K$. Show that $f$ has a multiple root in some larger field exactly if $f' = 0$. Conclude that this is impossible if $K$ contains the rational numbers, and also if $K$ is finite.
+++ A hint
Let $a$ be a common root of $f$ and $f'$. What is the minimal polynomial of $a$?
+++ Another hint
In a finite field with $p$ ones equal to $0$ each element is a $p$th power. Why?
+++ Ours
If $f' = 0$, each root of $f$ is a root of $f'$, and so it is multiple. Conversely let $a$ be a common root. $f$ is, up to a constant factor, the minimal polynomial of $a$. So $f$ divides $f'$. But $f'$ has a smaller degree. So $f' = 0$.

If $K$ contains $\mathbb{Q}$, the derivative of a polynomial of degree $n \ge 1$ has the degree $n - 1$ and is not $0$.

If $K$ is finite, let $p$ be the prime for which $p$ ones are $0$. The map $c \mapsto c^p$ keeps sums, and only $0$ goes to $0$. So different elements have different images, and as $K$ is finite, all elements are $p$th powers. If $f' = 0$, only exponents divisible by $p$ occur, $f = \sum c_ix^{ip}$ with $c_i = d_i^p$. So $f = \left(\sum d_ix^i\right)^p$, and it is not irreducible.
:::

What remains are infinite fields in which $p$ ones are $0$. And there it does happen. Let $t$ be a variable and $K = \mathbb{F}_p(t)$ the field of the fractions in $t$ with coefficients modulo $p$. Consider $x^p - t$.

:::try oneroot
Show that $x^p - t$ is irreducible over $K = \mathbb{F}_p(t)$ and has only one root, $p$ times.
+++ A hint
If $a$ is a root, then $x^p - t = x^p - a^p = \dots$
+++ Ours
Let $a$ be a root in a larger field. Then $x^p - t = x^p - a^p = (x - a)^p$. So $a$ is the only root.

A factor over $K$ with leading coefficient $1$ is $(x - a)^j$ for some $j$. Let $0 < j < p$. The coefficient in front of $x^{j-1}$ is $-ja$, and it is in $K$. As $j \ne 0$ in $K$, $a$ is in $K$. So $a = \frac uv$ with polynomials $u, v$ in $t$, and $u^p = tv^p$. On the left the degree is divisible by $p$, on the right it leaves the remainder $1$. This is impossible.
:::

:::law When irreducible polynomials have multiple roots
An irreducible polynomial has a multiple root in some larger field exactly if its derivative is $0$ as a polynomial. This happens neither over fields that contain $\mathbb{Q}$ nor over finite fields.
:::

[An irreducible polynomial repeats all its roots or none](R:dev.fld.layers.equal-multiplicity.six-three-two), and each equally often. Over a finite field we may now count square factors instead of multiple roots.

:::try census
Let $K$ be a field with $q$ elements, and let $S_n$ be the number of polynomials of degree $n$ with leading coefficient $1$ that have no multiple root. Show that $S_n = q^n - q^{n-1}$ for each $n \ge 2$.
+++ A hint
Each polynomial with leading coefficient $1$ is $s\,h^2$ in exactly one way, where $s$ and $h$ have the leading coefficient $1$ and $s$ has no square factor.
+++ Another hint
Sort all $q^n$ polynomials by the degree of $h$, and do the same for degree $n - 2$.
+++ Ours
Factor a polynomial with leading coefficient $1$ into irreducible ones that also have the leading coefficient $1$. If $g$ occurs $2k$ or $2k+1$ times, put $g^k$ into $h$, and in the second case one $g$ into $s$. There is no other way. By the last law different irreducible factors with multiplicity one give no multiple root: each of them has only simple roots, and two different ones have no common root, since the minimal polynomial of a root is determined by the root. So $S_n$ counts the polynomials without a square factor.

If $h$ has the degree $k$, there are $q^k$ choices for $h$ and $S_{n-2k}$ for $s$. So
$$q^n = S_n + q\,S_{n-2} + q^2S_{n-4} + \dots$$
For $n - 2$ this says $q^{n-2} = S_{n-2} + q\,S_{n-4} + \dots$. Multiply it by $q$ and subtract: $q^n - q^{n-1} = S_n$.
:::

*Of all polynomials of a given degree from $2$ on, exactly one in $q$ has a multiple root.* The degree does not matter at all.

:::answer 1
**What does it mean that a derivative is zero?** You know now two very different things that it can mean. Which ones? Do they have something in common?
:::

# Equal sums
@ How close can a cube come to a square?

The cube $8$ and the square $9$ differ by $1$. Can larger cubes and squares that are not equal come as close as this? How close can they come? For whole numbers we leave these questions open here. Ask the same for polynomials with complex coefficients: how small can the degree of $f^3 - g^2$ be, if it is not $0$?

:::piece near
:::

*Choose $a$, $b$ and $c$ such that as much as possible disappears, but not everything: $f^3 - g^2$ must not be $0$.* Which settings make its degree as small as possible, and what is this degree?

Perhaps larger polynomials can come closer than small ones. There is so much more to choose. The answer hangs on a derivative, and it concerns all sums, not only cubes and squares.

Let $a + b = c$ be an equation between polynomials over some field, none of them $0$ and no two of them with a common root in any larger field. We look for something that the derivative makes out of all three together. Put
$$W = ab' - a'b .$$

:::try threefaces
(a) Show that also $W = cb' - c'b$ and $W = ac' - a'c$.

(b) Show that $W = 0$ only if $a' = b' = c' = 0$.

(c) Let $r$ be a root of $a$, $b$ or $c$ in a larger field, and let it be there $e$ times. Show that $(x - r)^{e-1}$ divides $W$.
+++ A hint
For (b): if $ab' = a'b$, then $a$ divides $a'b$ and has no factor in common with $b$.
+++ Ours
(a) Put $c = a + b$: $cb' - c'b = ab' + bb' - a'b - b'b = W$. In the same way $ac' - a'c = W$.

(b) Let $ab' = a'b$. As $a$ and $b$ have no common factor, $a$ divides $a'$. The degree of $a'$ is smaller, so $a' = 0$. Then $ab' = 0$, so $b' = 0$, and $c' = 0$.

(c) By (a) each of $a$, $b$, $c$ occurs in an expression for $W$. Let it be $a = (x - r)^eu$. Then $(x - r)^{e-1}$ divides $a$ and $a' = e(x-r)^{e-1}u + (x-r)^eu'$, and so it divides $W$. For $b$ and $c$ it is the same.
:::

:::try stothers
Let $N$ be the number of *different* roots of $abc$ in a larger field over which all three are products of factors of degree $1$. Show: if $a', b', c'$ are not all $0$, then the degrees of $a$, $b$ and $c$ are at most $N - 1$.
+++ A hint
What is the degree of $W$ at most, and what at least?
+++ Ours
No root belongs to two of the three. By (c) $W$ is divisible by the product of all $(x - r)^{e-1}$. The $e$ add up to $\deg a + \deg b + \deg c$, and there are $N$ of them. As $W \ne 0$,
$$\deg a + \deg b + \deg c - N \le \deg W \le \deg a + \deg b - 1 .$$
So $\deg c \le N - 1$. With the other two expressions for $W$ one gets the same for $a$ and $b$.
:::

:::law Two polynomials and their sum
Let $a + b = c$ with polynomials other than $0$, no two of which have a common root in a larger field, and let their derivatives not all be $0$. If the product $abc$ has $N$ different roots in a large enough field, then $a$, $b$ and $c$ have at most the degree $N - 1$.
:::

Walter Stothers published this in 1981, and Richard Mason found it again shortly afterwards. In words: *if a sum has to come out right, one cannot repeat roots as one likes.* Cubes and squares do nothing but repeat roots.

:::try cubes
Let $f$ and $g$ be complex polynomials without a common root, $f$ not constant, and $h = f^3 - g^2 \ne 0$. Show that $\deg h \ge \frac12\deg f + 1$.
+++ A hint
Use the law for $f^3$ and for $g^2$, and add the two.
+++ Ours
$h + g^2 = f^3$, and no two of the three have a common root. $f^3$ has at most $\deg f$ different roots, $g^2$ at most $\deg g$, and $h$ at most $\deg h$. The derivatives are not all $0$, since $f^3$ is not constant. So
$$3\deg f \le \deg f + \deg g + \deg h - 1 , \qquad 2\deg g \le \deg f + \deg g + \deg h - 1 .$$
The sum is $3\deg f + 2\deg g \le 2\deg f + 2\deg g + 2\deg h - 2$. So $\deg f \le 2\deg h - 2$.
:::

For $\deg f = 2$ this gives $\deg h \ge 2$. If $f$ and $g$ have a common root $r$, then $(x-r)^2$ divides $h$, and the degree is at least $2$ as well. With $f = x^2 + 2$ and $g = x^3 + 3x$ all that is left is $3x^2 + 8$. Nothing comes closer, unless $f$ and $g$ are both constant. *Without a common root the bound grows with the degree of $f$: the larger $f$ is, the larger is the degree that must be left.*

And whole numbers? Put prime factors in place of roots. For $a + b = c$ without a common factor one would expect that $c$ is at most the product of the different primes in $abc$. This is false: for $1 + 8 = 9$ the product is only $2 \cdot 3 = 6$. The abc conjecture of 1985 says that something a little weaker is true. In December 2026 proofs of it were published, and [the computer version of one of them has been checked](https://math.mit.edu/~drew/abc/).

And where the derivatives *are* all $0$? Modulo $p$ we have
$$x^p + 1 = (x + 1)^p ,$$
and the three polynomials $x^p$, $1$ and $(x+1)^p$ have only the two roots $0$ and $-1$ together, though the degree is $p$. The bound fails as badly as one likes. But look closely: it *can* fail only there. This can be used.

:::try fermat
Let $K$ be an algebraically closed field and $n \ge 3$. If $p$ ones are $0$ in $K$ for a prime $p$, let $p$ be no divisor of $n$. Show that $f^n + g^n = h^n$ has no solution with polynomials other than $0$, no two of which have a common root, except constants.
+++ A hint
Suppose first that the derivatives of $f^n, g^n, h^n$ are not all $0$.
+++ Another hint
If they are all $0$, then $f' = g' = h' = 0$. What can one do with $f$, $g$ and $h$ then?
+++ Ours
Let $m$ be the largest of the three degrees, $m \ge 1$. Suppose first that not all three derivatives are $0$. The product has at most $3m$ different roots. So $nm \le 3m - 1$, and $n < 3$. This is false.

If all are $0$, then $nf^{n-1}f' = 0$, and as $n \ne 0$ in $K$, $f' = 0$. In the same way $g' = h' = 0$. If $K$ contains $\mathbb{Q}$, all three are constant. If not, only exponents divisible by $p$ occur, and as each element of $K$ is a $p$th power, $f = F^p$, $g = G^p$, $h = H^p$. Now $(F^n + G^n - H^n)^p = f^n + g^n - h^n = 0$. So $F$, $G$, $H$ is again a solution without common roots, and the largest degree is $\frac mp$. One can repeat this only finitely often before the first case occurs.
:::

*Blindness is not the end of an argument.* If the derivative sees nothing, one takes a $p$th root and looks again.

:::found
- A move that empties every box after $p$ steps
- Over $q$ numbers one polynomial in $q$ has a multiple root, for every degree from $2$ on
- A bound for sums that can fail only where all slopes are zero
:::

# Slopes without drawing
@ How does one differentiate what one knows only from an equation?

On the circle $x^2 + y^2 = 1$ one finds the slope without solving for $y$. Differentiate both sides, $2x + 2yy' = 0$. So $y' = -\frac xy$. Only where $y = 0$ this says nothing, and there the circle stands upright.

No limit was used. So it should also work where a curve consists of a few scattered points.

:::piece tangent
:::

*Here are all points with $y^2 = x^3 + ax + b$ modulo $p$. Press one of them.* The line through it has the slope that one gets from the equation: $2yy' = 3x^2 + a$. How often does it meet the curve? What happens at the points with $y = 0$?

:::try touching
Let $p$ be odd, $(x_0, y_0)$ a point of the curve with $y_0 \ne 0$, and $s = \frac{3x_0^2 + a}{2y_0}$. Show that the line with the slope $s$ through this point meets the curve there at least twice, if one counts with multiplicity: put $y = y_0 + s(x - x_0)$ into the equation, and show that $x_0$ is a multiple root of the polynomial that arises.
+++ A hint
A multiple root is a common root of a polynomial and its derivative.
+++ Ours
Let $g = x^3 + ax + b - \left(y_0 + s(x - x_0)\right)^2$. Then $g(x_0) = x_0^3 + ax_0 + b - y_0^2 = 0$, and $g'(x_0) = 3x_0^2 + a - 2y_0s = 0$. So $x_0$ is a multiple root.
:::

This is what "tangent" means where nothing is near to anything else. There is even one more point at most. The three roots of $g$ add up to $s^2$.

Now let us ask in general. A **derivation** of a field is a map $D$ from the field to itself with $D(u + v) = Du + Dv$ and $D(uv) = u\,Dv + v\,Du$. Suppose that a field $M$ has one, and that we enlarge $M$ by a root $a$ of an irreducible polynomial $f$. Can one differentiate $a$ too? If $Da$ exists, then we can differentiate the equation $f(a) = 0$. Let $f^D$ be the polynomial whose coefficients are the derivatives of the coefficients of $f$. Then
$$0 = D(f(a)) = f^D(a) + f'(a) \cdot Da .$$

This is one linear equation for one unknown. Such an equation has one solution, or it is satisfied by everything, or it has none.

:::try extend
Let $f$ have the leading coefficient $1$.
(a) Show that for each $w$ in $M(a)$ with $f^D(a) + f'(a)\,w = 0$ there is exactly one derivation of $M(a)$ that agrees with $D$ on $M$ and has $Da = w$.

(b) Conclude: if $f' \ne 0$, then $D$ can be continued in exactly one way. If $f' = 0$ and $f^D = 0$, one can choose $Da$ freely. If $f' = 0$ and $f^D \ne 0$, one cannot continue $D$ at all.
+++ A hint
For (a) define $D(g(a)) = g^D(a) + g'(a)\,w$. What must be checked, since $g$ is not determined by $g(a)$?
+++ Another hint
For (b): both $f'$ and $f^D$ have a smaller degree than $f$. When do they vanish at $a$?
+++ Ours
(a) Each element of $M(a)$ is $g(a)$ with a polynomial $g$ over $M$. The rules force $D(g(a)) = g^D(a) + g'(a)\,w$. Let $E(g)$ be the right side. For polynomials we have $(gh)^D = g^Dh + gh^D$ and $(gh)' = g'h + gh'$. So $E(gh) = E(g)\,h(a) + g(a)\,E(h)$.

If $g(a) = \tilde g(a)$, then $g - \tilde g = fk$, and $E(fk) = E(f)\,k(a) + f(a)\,E(k) = 0$, since $E(f) = 0$ by the choice of $w$ and $f(a) = 0$. So $D(g(a)) = E(g)$ does not depend on $g$. It satisfies the rules for sums and products.

(b) $f'$ has a smaller degree than the minimal polynomial $f$ of $a$. So $f'(a) = 0$ only if $f' = 0$. The leading coefficient of $f$ is $1$ and has the derivative $0$. So $f^D$ also has a smaller degree, and $f^D(a) = 0$ only if $f^D = 0$. If $f'(a) \ne 0$, the equation for $w$ has the only solution $-\frac{f^D(a)}{f'(a)}$. If $f'(a) = 0$, it says $f^D(a) = 0$. Either this is true and each $w$ is allowed, or it is false and none is.
:::

:::law Three cases
Let $D$ be a derivation of $M$, and let $a$ be a root of an irreducible polynomial $f$ over $M$ with leading coefficient $1$. If $f' \ne 0$, there is exactly one continuation of $D$ to $M(a)$, and $Da = -\frac{f^D(a)}{f'(a)}$. If $f' = 0$, then $Da$ can be any element of $M(a)$ if $f^D = 0$, and there is no continuation if $f^D \ne 0$.
:::

So the slope of an algebraic function is no gift of analysis. The equation already contains it.

Two examples, with $p$ ones equal to $0$ and $D$ the usual derivative of $\mathbb{F}_p(x)$. The square root of $x$ has the slope $\frac1{2\sqrt x}$ as always, if $p$ is odd. And the $p$th root of $x$? Its polynomial is $z^p - x$. The derivative with respect to $z$ is $0$, but $f^D = -1$. *The $p$th root of $x$ has no slope, and one cannot give it one.*

The case in which one can choose freely is the most interesting. Let everything in $M$ stand still, $D = 0$ on $M$. Can $a$ move nevertheless?

If $f' \ne 0$, then $Da = 0$. The number $a$ is held fast by its equation. If the degree of $f$ is larger than $1$, there are other places, the other roots of $f$ in an [algebraically closed field](A:fld.galois.closure) around $M(a)$. To each of them one can *jump*: there is a map of $M(a)$ into that field that keeps sums, products and the elements of $M$ and sends $a$ there. The new place need not lie in $M(a)$. But $a$ cannot move a little.

If $f' = 0$, then $Da$ can be anything. What does that mean? Take a new sign $\varepsilon$ with $\varepsilon^2 = 0$, though $\varepsilon$ is not $0$: a step so small that its square no longer counts. A derivation is a way to move all numbers by such a step without disturbing sums and products. For if each $u$ goes to $u + Du\,\varepsilon$, then
$$(u + Du\,\varepsilon)(v + Dv\,\varepsilon) = uv + (u\,Dv + v\,Du)\,\varepsilon ,$$
and this is where $uv$ goes. For $z^p - t$ one sees it at once: $(a + w\varepsilon)^p = a^p + w^p\varepsilon^p = t$ for every $w$. The number $a$ can leave its place in any direction, and its equation does not notice it. We say that $a$ can *glide*. It has nowhere to jump to, since there is no other root.

:::piece places
:::

*This is $x^n - t$ modulo $p$, over the fractions in $t$. It is irreducible for each $n$, [since it has the degree $1$ in $t$](R:dev.fld.layers.equal-multiplicity.six-three-two). Choose $n$ and $p$.* How many different roots are there, and when can a root glide?

:::try places
Let $n = p^dm$, where $p$ does not divide $m$. Show that $x^n - t$ has exactly $m$ different roots, each $p^d$ times.
+++ A hint
Begin with a root $c$ of $x^m - s$, where $s^{p^d} = t$.
+++ Ours
Let $s$ be the element of a larger field with $s^{p^d} = t$. Then $x^n - t = (x^m)^{p^d} - s^{p^d} = (x^m - s)^{p^d}$. The polynomial $x^m - s$ has the derivative $mx^{m-1}$. As $m \ne 0$ and $s \ne 0$, the two have no common root. So $x^m - s$ has $m$ different roots.
:::

[Every finite extension consists of two floors](R:dev.fld.layers.two-layers.the-hidden-half): below one that is seen completely by jumping, and above it one without a choice: as soon as one has said where the lower floor goes, there is exactly one place for each number of the upper one. If the upper floor is more than nothing, [something at its top can glide](R:dev.fld.layers.no-derivations.a-step-without-length). If it is missing, nothing can.

:::answer 2
**What does it mean that a derivative is zero?** There were functions, roots and now numbers that can or cannot move. Say it in one sentence that fits all three.
:::

# An equation for growth
@ Which functions are their own derivative?

$y' = y$ describes what grows just as fast as it is large. Over the real numbers it has the solutions $ce^x$. None of them except $0$ is a fraction of polynomials. For let $y = \frac uv \ne 0$ with real polynomials $u$ and $v$. Then $y' = y$ says $u'v - uv' = uv$. But the right side has the degree $\deg u + \deg v$, and the left side is $0$ or has a smaller one. Modulo $p$ there is a shorter way.

:::try growth
Show that $y' = y$ has no solution other than $0$ in $K(x)$, if $p$ ones are $0$ in $K$.
+++ A hint
Differentiate $p$ times.
+++ Ours
If $y' = y$, then $D^py = y$. But $D^p = 0$ in all of $K(x)$: for polynomials we know it, and
$$D^p\left(\frac fh\right) = D^p\left(\frac{fh^{p-1}}{h^p}\right) = \frac{D^p(fh^{p-1})}{h^p} = 0 ,$$
because $h^p$ is a constant of $D$. So $y = 0$.
:::

*What is emptied by five moves cannot reproduce itself.* And what about $y' = ay$, where $a$ is another fraction? For $a = \frac1x$ one solution is $y = x$. All others are $cx$ with a constant $c$ of $D$, since $\left(\frac yx\right)' = 0$. For $a = \frac1{2x}$ one would like to take $\sqrt x$, which is not a fraction. But modulo $7$ we have $\frac12 = 4$, and $y = x^4$ has the derivative $4x^3 = \frac4x\,y$. So there is a solution other than $0$, and one that depends on the prime. How can one see for any $a$ whether there is one other than $0$?

For $y' = y$ it was enough to differentiate $p$ times. Do the same with the whole equation: put $\nabla u = u' - au$. We look for a $u \ne 0$ with $\nabla u = 0$, and we ask what happens if one applies $\nabla$ again and again.

:::try ladder
$\nabla(fu)$ need not be $f\,\nabla u$. Calculate the difference for $f$ and $u$ in $K(x)$. Then find $\nabla^p(fu)$. What kind of operation is $\nabla^p$?
+++ A hint
$\nabla(fu) = f'u + f\,\nabla u$. What comes out if one does it $p$ times?
+++ Ours
As for the product rule, one gets by applying $\nabla(fu) = f'u + f\,\nabla u$ again and again
$$\nabla^p(fu) = \sum_{k=0}^p \binom pk\,D^kf \cdot \nabla^{p-k}u .$$
For $0 < k < p$ the number $\binom pk$ is divisible by $p$. For $k = p$ we have $D^pf = 0$. What remains is $f\,\nabla^pu$. Let $\psi = \nabla^p(1)$. With $u = 1$ this says $\nabla^p(f) = \psi f$ for all $f$. So $\nabla^p$ is multiplying by the fraction $\psi$.
:::

Something remarkable has happened. $\nabla$ is an operation with derivatives, but if one does it $p$ times, *all differentiating has cancelled out*, and what is left is multiplying by one fraction $\psi = \nabla^p(1)$.

:::try ptest
Show that $y' = ay$ has a solution $y \ne 0$ in $K(x)$ exactly if $\psi = 0$.
+++ A hint
One direction is short. For the other: $K(x)$ has the dimension $p$ over the constants of $D$, and $\nabla$ is a linear map there.
+++ Ours
If $\nabla y = 0$ and $y \ne 0$, then $\psi y = \nabla^py = 0$, so $\psi = 0$.

Conversely let $\psi = 0$. Then $\nabla^p = 0$. If $c$ is a constant of $D$, then $\nabla(cu) = c\,\nabla u$. So $\nabla$ is a linear map of a space of the dimension $p$ over the constants. If only $0$ went to $0$, it could be undone, and $\nabla^p$ as well. But $\nabla^p = 0$, and the space is not $0$. So there is a $y \ne 0$ with $\nabla y = 0$.
:::

:::law The test
Let $p$ ones be $0$ in the field $K$, and let $a$ be in $K(x)$. Begin with $1$ and replace $u$ by $u' - au$, $p$ times. The equation $y' = ay$ has a solution other than $0$ in $K(x)$ exactly if the result is $0$.
:::

:::piece test
:::

*Choose an equation and press the primes one after the other.* "Yes" means that there is a solution other than $0$. For some equations all primes here say yes, for some none does, and for some the primes are divided. Write down which primes say yes for $a = \frac1{x^2+1}$ before you read on.

:::try arctan
Show that $y' = \frac y{x^2+1}$ has a solution other than $0$ in $\mathbb{F}_p(x)$ exactly if $p$ leaves the remainder $1$ on division by $4$.
+++ A hint
For these primes there is an $i$ with $i^2 = -1$ modulo $p$. Split $\frac1{x^2+1}$ into two fractions.
+++ Another hint
If $p$ leaves the remainder $3$, then $x^2 + 1$ is irreducible. Look at $p = 2$ separately. Make $y$ a polynomial, and look how often $x^2 + 1$ divides it.
+++ Ours
Let $p$ leave the remainder $1$. Then [$p = u^2 + v^2$ with positive whole numbers $u$ and $v$](A:ring.gauss.fermat), since $p$ is no square, and $p$ does not divide $v$, since $v < p$. So $i = \frac uv$ satisfies $i^2 = -1$ modulo $p$. Let $m$ be a whole number with $m = \frac1{2i}$ modulo $p$, and $y = \left(\frac{x-i}{x+i}\right)^m$. Then
$$\frac{y'}y = m\left(\frac1{x-i} - \frac1{x+i}\right) = \frac{2im}{x^2+1} = \frac1{x^2+1} .$$

In the other cases let $y \ne 0$ be a solution. If we multiply it by the $p$th power of its denominator, a constant of $D$, it remains a solution. So let $y$ be a polynomial, $(x^2+1)\,y' = y$.

If $p$ leaves the remainder $3$, then $x^2+1$ is irreducible modulo $p$. For a root $i$ would give $i^{p-1} = (-1)^{\frac{p-1}2} = -1$, since $\frac{p-1}2$ is odd. But $i^{p-1} = 1$ by Fermat's little theorem. Let $y = (x^2+1)^kv$, where $x^2+1$ does not divide $v$. Putting this in and dividing by $(x^2+1)^k$ gives
$$2kx\,v + (x^2+1)\,v' = v .$$
So $x^2+1$ divides $(2kx - 1)\,v$, and so it divides $2kx - 1$. But this has at most the degree $1$ and is not $0$.

If $p = 2$, then $x^2 + 1 = (x+1)^2$. Let $y = (x+1)^kv$, where $x + 1$ does not divide $v$. Then $k(x+1)\,v + (x+1)^2v' = v$. So $x+1$ divides $v$. This is false.
:::

Over the real numbers $e^{\arctan x}$ is a solution of this equation. The primes modulo which it has a solution other than $0$ among the fractions are just the odd primes that are [sums of two squares](A:ring.gauss.fermat). What has a function on the real line to do with this? More than one thinks.

A function $y$ is called *algebraic* if it satisfies a polynomial equation whose coefficients are fractions in $x$ with rational coefficients, not all of them $0$. We look at a function on an interval where it is defined. The function $\sqrt x$ for $x > 0$ is one. Is $e^x$ one?

:::try algebraic
Let $a$ be a fraction in $x$ with rational coefficients, and let $y \ne 0$ be an algebraic function with $y' = ay$ on an open interval in which no denominator of $a$ is $0$. Show that $y' = ay$ has a solution other than $0$ modulo $p$ for all primes $p$ with finitely many exceptions.
+++ A hint
On a smaller interval $y$ satisfies an irreducible equation $f(y) = 0$ with coefficients in $\mathbb{Q}(x)$. All roots of $f$ in a larger field satisfy the same differential equation. What does the product of the roots satisfy?
+++ Another hint
Let $c$ be this product and $d$ the number of roots. Then $c$ is in $\mathbb{Q}(x)$ and $c' = da\,c$. If the prime $p$ does not divide $d$, one can divide by $d$ modulo $p$.
+++ Ours
First we look for an irreducible equation for $y$. Since $y$ is continuous and not $0$ everywhere, there is a smaller open interval on which $y$ is nowhere $0$. Split the polynomial of the equation that $y$ satisfies over $\mathbb{Q}(x)$ into a fraction other than $0$ and irreducible factors with the leading coefficient $1$. Make the interval smaller again, so that none of the finitely many zeros of denominators lies in it and this fraction is not $0$ there. Now put in $y$. The product of the factors is $0$ on the interval. If the first factor is not $0$ everywhere on it, then it is nowhere $0$ on a smaller open interval, and there we go on with the other factors. At the end one factor $f$ has $f(y) = 0$ on a whole open interval $J$.

If $g$ is another polynomial over $\mathbb{Q}(x)$ with $g(y) = 0$ on $J$, outside of zeros of denominators, then $f$ divides $g$. For otherwise there would be polynomials $s$ and $t$ over $\mathbb{Q}(x)$ with $sf + tg = 1$, and at nearly every point of $J$ this would say $0 = 1$.

Differentiate $f(y) = 0$ on $J$. This gives $f^D(y) + y'f'(y) = 0$, where $f^D$ has the derivatives of the coefficients of $f$ as its coefficients. So $f^D(y) + ay\,f'(y) = 0$ on $J$, and $f$ divides the polynomial $f^D(z) + az\,f'(z)$.

Let $d$ be the degree of $f$. Now we leave the functions and take the roots $y_1, \dots, y_d$ of $f$ in a field that contains $\mathbb{Q}(x)$. As $f' \ne 0$, there is by the law of the three cases exactly one derivation on each field $\mathbb{Q}(x, y_i)$ that continues the usual one, and $Dy_i = -\frac{f^D(y_i)}{f'(y_i)}$ is the same formula for all $i$. The polynomial $f^D(z) + az\,f'(z)$ vanishes at all $y_i$, since $f$ divides it. So $Dy_i = ay_i$ for all $i$. (In the field that all the roots generate one adjoins one root after the other, and $D$ is continued in one way only.)

So $c = y_1y_2 \cdots y_d$ satisfies $c' = da\,c$. Up to its sign $c$ is the last coefficient of $f$. So it is in $\mathbb{Q}(x)$. It is not $0$, for otherwise the irreducible $f$ would be $z$, and $y$ would be $0$ on $J$.

Multiply $c$ by a rational number such that $c = \frac uv$, where $u$ and $v$ have whole coefficients, and in neither of them all coefficients have a common divisor greater than $1$. Then modulo each prime $u$ and $v$ are not $0$. Let $p$ be a prime that does not divide $d$ and modulo which $a$ makes sense, that is, no denominator becomes $0$. Then $c' = da\,c$ also holds modulo $p$. Let $m$ be a whole number with $md = 1$ modulo $p$. For $Y = c^m$ we have
$$\frac{Y'}Y = m\,\frac{c'}c = mda = a .$$
:::

*So $e^x$ is not algebraic, for modulo no prime $y' = y$ has a solution other than $0$ among the fractions.* And $e^{\arctan x}$ is not algebraic, because infinitely many primes leave the remainder $3$ on division by $4$. For if some such primes are given, multiply them, and take $4$ times the product minus $1$. This number is odd and leaves the remainder $3$. So not all its prime factors leave the remainder $1$. One of them leaves the remainder $3$, and it is none of the given ones. One learns something about functions on the real line by asking all primes, one after the other.

Does the way back work too? Suppose that $y' = ay$ has a solution other than $0$ among the fractions modulo nearly all primes. One needs a fact about numbers: *an irreducible polynomial with rational coefficients and a degree of at least $2$ has no root modulo $p$ for infinitely many primes $p$.* It is proved [by counting prime ideals](A:x.nt.dedekind-zeta.roots) for whole coefficients and the leading coefficient $1$. That is enough: if $g$ of degree $n$ has the leading coefficient $1$ and $k$ is a common denominator of the others, take $k^n g\left(\frac zk\right)$.

:::try wayhome
Let $a$ be in $\mathbb{Q}(x)$, and let $y' = ay$ have a solution other than $0$ in $\mathbb{F}_p(x)$ for all primes $p$ with finitely many exceptions. Show that
$$a = \frac{c_1}{x - r_1} + \dots + \frac{c_m}{x - r_m}$$
with *different* complex numbers $r_i$ and *rational* $c_i$. So $y = (x - r_1)^{c_1} \cdots (x - r_m)^{c_m}$ is an algebraic solution.
+++ A hint
Modulo $p$ let $y = \prod (x - r)^{m_r}$. What is $\frac{y'}y$?
+++ Another hint
Complex numbers have no remainders modulo $p$. But an equation between polynomials with rational coefficients remains true modulo all primes that divide none of the denominators. If $u$ and $v$ have no common factor, there is such an equation $su + tv = 1$.
+++ A third hint
Let $c$ be one of the numbers above the partial fractions of $a$, and $q$ its minimal polynomial over $\mathbb{Q}$. Show that $q$ has a root modulo nearly all $p$.
+++ Ours
Modulo $p$ a solution $y$ is, in a large enough field, a constant times a product of powers $(x - r)^{m_r}$ with whole numbers $m_r$. So $a = \frac{y'}y = \sum \frac{m_r}{x - r}$. There is no polynomial part, no higher power of $x - r$ in a denominator, and what stands above is a remainder modulo $p$.

If $a = 0$, the sum is empty. Otherwise write $a = \frac uv$, where $u$ and $v$ are polynomials over $\mathbb{Q}$ without a common factor and $v$ has the leading coefficient $1$. We take only finitely many polynomials over $\mathbb{Q}$ and finitely many equations between them. All of them can be read modulo nearly all $p$, and we may leave out finitely many primes more. So $u$ and $v$ keep their degrees. There are polynomials $s$ and $t$ over $\mathbb{Q}$ with $su + tv = 1$. So $u$ and $v$ have no common factor modulo nearly all $p$ either.

If $v$ had a multiple root, then $v = g^2w$, where $g$ and $w$ have rational coefficients and the leading coefficient $1$, and $g$ is not constant. This remains so modulo nearly all $p$. Then a higher power of some $x - r$ would stand in the denominator of $a$, and that is impossible. If the degree of $u$ were not smaller than that of $v$, there would be a polynomial part modulo nearly all $p$, and that is impossible too. So over $\mathbb{C}$ we have $a = \sum \frac{c_i}{x - r_i}$ with the different roots $r_i$ of $v$ and, as one finds by multiplying with $x - r_i$, $c_i = \frac{u(r_i)}{v'(r_i)}$.

It remains to show that $c = c_i$ is rational. Let $r = r_i$, let $h$ be the minimal polynomial of $r$ over $\mathbb{Q}$, and $q$ that of $c$, of degree $n$. If one multiplies $q\left(\frac u{v'}\right)$ by $(v')^n$, one gets a polynomial $k$ over $\mathbb{Q}$, and $k(r) = 0$. So $h$ divides $k$, and it divides $v$. And $v$ and $v'$ have no common factor. All this remains true modulo nearly all $p$, for the last point again by an equation with the sum $1$. Take such a $p$, and let $\varrho$ be a root of $h$ modulo $p$ in a larger field. Then $v(\varrho) = 0$ and $k(\varrho) = 0$, but $v'(\varrho) \ne 0$. So $\frac{u(\varrho)}{v'(\varrho)}$ is a root of $q$ modulo $p$. But this is the number that stands above $x - \varrho$ in $a$ modulo $p$. So it is a remainder modulo $p$. So $q$ has a root modulo nearly all $p$. By the fact about numbers its degree is $1$, and $c$ is rational.

Finally $y = \prod (x - r_i)^{c_i}$ satisfies $\frac{y'}y = a$. If $n$ is a common denominator of the $c_i$, then $y^n$ is a fraction with coefficients that are algebraic numbers. These numbers satisfy equations with rational coefficients themselves, and so $y$ satisfies one with coefficients in $\mathbb{Q}(x)$. So $y$ is algebraic.
:::

So for these equations the primes decide whether there is an algebraic solution other than $0$. In 1969 Alexander Grothendieck asked a question of this kind for *all* systems of linear differential equations, with several unknown functions at once. One must then ask for as many independent solutions as there are unknown functions. It has become [one of the great questions of the subject](https://en.wikipedia.org/wiki/Grothendieck%E2%80%93Katz_p-curvature_conjecture).

:::found
- Three cases for a slope: one, any, none
- An operation with derivatives that becomes a multiplication if one repeats it $p$ times
- A proof that $e^x$ is not algebraic, by asking the primes
- For $y' = ay$ the primes know whether there is an algebraic solution other than $0$
:::

# A sharper eye
@ Can one see what the derivative does not see?

Modulo $p$ the derivative does not see that $x^p$ moves. But one *can* see it. Move $x$ a little, by $h$, and calculate:
$$(x + h)^p = x^p + h^p .$$
Something changes, but only in the $p$th power of $h$. The step $\varepsilon$ with $\varepsilon^2 = 0$ was too small to show it. The derivative asks what stands in front of $h^1$. *One has to ask for what stands in front of $h^p$.*

For a polynomial $f$ write
$$f(x + h) = f + H_1f \cdot h + H_2f \cdot h^2 + H_3f \cdot h^3 + \dots$$
$H_1$ is the derivative. Over the rational numbers $H_kf$ is the $k$th derivative divided by $k!$. Modulo $p$ one cannot divide by $p!$. But $H_p$ exists all the same, since it was not defined by dividing. These are the *Hasse derivatives*. By the binomial theorem
$$H_k\,x^n = \binom nk\,x^{n-k} .$$
So $H_k$ sees the power $x^n$ exactly if $\binom nk$ is not divisible by $p$.

:::piece eyes
:::

*Row $n$ stands for $x^n$, column $k$ for the eye $H_k$. A square is filled if the eye sees the power. Move the slider, and look at which powers the eye misses.* Then change the prime. Where does the pattern repeat itself?

It is Pascal's triangle modulo $p$, and Édouard Lucas found its rule in 1878.

:::try digits
Write $n$ and $k$ with digits in base $p$, $n = n_0 + n_1p + n_2p^2 + \dots$ and $k = k_0 + k_1p + k_2p^2 + \dots$. Show that $H_k$ sees $x^n$ exactly if no digit of $k$ is larger than the digit of $n$ in the same place.
+++ A hint
Modulo $p$ we have $(1 + h)^p = 1 + h^p$. Take $(1 + h)^n$ apart in this way.
+++ Ours
Modulo $p$ we have $(1+h)^{p^i} = 1 + h^{p^i}$. So
$$(1+h)^n = (1+h)^{n_0}\,(1+h^p)^{n_1}\,(1+h^{p^2})^{n_2} \cdots$$
On the right there is at most one way to get $h^k$, since the digits of $k$ say what must be taken from each factor: $h^{k_ip^i}$ from the factor with $n_i$. This is possible exactly if $k_i \le n_i$ for all $i$. If it is not possible, $h^k$ does not occur, and one of the numbers $\binom{n_i}{k_i}$ is $0$. So in each case modulo $p$
$$\binom nk = \binom{n_0}{k_0}\binom{n_1}{k_1}\binom{n_2}{k_2} \cdots$$
For digits $n_i < p$ the number $\binom{n_i}{k_i}$ is a divisor of $n_i!$ if $k_i \le n_i$, so not divisible by $p$. If $k_i > n_i$, it is $0$.
:::

So $H_1$ looks at the last digit only, and $H_p$ at the second one.

:::try hassemultiple
Let $f \ne 0$ be a polynomial over any field. Show that $(x - a)^m$ divides $f$ exactly if $H_0f, H_1f, \dots, H_{m-1}f$ are all $0$ at $a$, where $H_0f = f$.
+++ A hint
Put $a$ in place of $x$ and $x - a$ in place of $h$.
+++ Ours
$f(x) = f(a + (x - a)) = \sum_k (H_kf)(a)\,(x-a)^k$. This is the way to write $f$ with powers of $x - a$. $(x-a)^m$ divides $f$ exactly if the terms with $k < m$ are missing.
:::

With the ordinary derivatives this is false modulo $p$: at $0$ the polynomial $x^p$ and all its derivatives are $0$, but $x^{p+1}$ does not divide it. The eyes $H_k$ count correctly in every field.

:::try floors
Let $p$ ones be $0$ in $K$, and let $f$ be a polynomial over $K$.
(a) Let $f' = 0$, so $f = g(x^p)$. Show that $H_pf = g'(x^p)$.

(b) Show that $H_1f = H_pf = H_{p^2}f = \dots = 0$ only if $f$ is constant.
+++ A hint
$f(x + h) = g(x^p + h^p)$.
+++ Ours
(a) $f(x+h) = g\left((x+h)^p\right) = g(x^p + h^p) = g(x^p) + g'(x^p)\,h^p + \dots$, where the further terms contain $h^{2p}, h^{3p}, \dots$. In front of $h^p$ stands $g'(x^p)$.

(b) From $H_1f = 0$ follows $f = g(x^p)$. From $H_pf = 0$ follows $g' = 0$, so $g$ is a polynomial in $x^p$, and $f$ one in $x^{p^2}$. In the same way $H_{p^2}f = 0$ makes it one in $x^{p^3}$, and so on. If $f$ had the degree $n \ge 1$, $n$ would be divisible by all powers of $p$.
:::

:::law All eyes together
Modulo $p$ the operation $H_{p^i}$ sees the power $x^n$ exactly if the digit of $n$ in front of $p^i$ is not $0$. A polynomial for which $H_1, H_p, H_{p^2}, \dots$ are all $0$ is constant.
:::

So the first answer was not wrong. *Who does not change for any eye stands still.* The derivative is one eye of many, and over the rational numbers one is enough, since there everything else follows from it.

Two things remain that no choice of $k$ removes.

*With two directions one number is not enough.* Where the derivative of an irreducible polynomial is never $0$, [one element generates every finite extension](A:fld.galois.primitive). Let now $s$ and $t$ be two variables, $K = \mathbb{F}_p(s, t)$, and let $L$ arise from $K$ by two roots $b$ and $c$ with $b^p = s$ and $c^p = t$. It has the degree $p^2$: $K(b)$ consists of the fractions in $b$ and $t$, and $t$ is no $p$th power there.

:::try twodirections
Show that no element generates $L$ over $K$ alone, and that there are infinitely many fields between $K$ and $L$.
+++ A hint
What is the $p$th power of an element of $L$?
+++ Another hint
Consider the fields $K(b + uc)$ for $u$ in $K$.
+++ Ours
An element of $L$ is $z = \sum k_{ij}\,b^ic^j$ with $k_{ij}$ in $K$. So $z^p = \sum k_{ij}^p\,s^it^j$ is in $K$. So $z$ has at most the degree $p$ over $K$, and $K(z)$ is not $L$.

Let $u \ne v$ be in $K$, and let $K(b + uc) = K(b + vc)$. This field contains the difference $(u - v)c$, so also $c$ and $b$. Then it is $L$. But it is generated by one element. So the fields $K(b + uc)$ are all different, and $K$ is infinite.
:::

For a finite extension $L$ of $K$ in which something can glide while $K$ stands still, [the number of elements that one needs is the number of independent directions](R:dev.fld.layers.generators.one-number-for-two) in which it can do so.

*Nearly everywhere is not everywhere.* On the real line there is a continuous function that has the slope $0$ at every point outside a set of length $0$ and still climbs from $0$ to $1$: [the staircase of Cantor](A:ana.lebesgue.false-staircase.witness). It climbs in the few places where nobody looks. This set has infinitely many points. With finitely many exceptions it could not happen: a continuous function that has the slope $0$ everywhere else is constant between them, and so everywhere. So also on the real line one must say what "nearly" means.

## Your own choice

Here nobody says what to differentiate.

:::try samezeros
**Two polynomials with the same marks.** Let $f$ and $g$ be complex polynomials, not constant. They vanish at the same points, and they take the value $1$ at the same points. How often they do so at each point is not known. Show that $f = g$. Is this also true modulo $p$, if one looks at the points of all larger fields?
+++ A hint
Let $f$ have at least the degree of $g$, $n = \deg f$. At how many points does $f - g$ vanish?
+++ Another hint
Points at which $f$ takes the value $0$ or $1$ more than once are roots of $f'$.
+++ Ours
Let $n = \deg f \ge \deg g$. The roots of $f$ and those of $f - 1$, counted with multiplicity, are $2n$ together. Let $r$ be a root with the multiplicity $e$ of one of them, say $F = (x-r)^eu$ with $u(r) \ne 0$. Both have the derivative $f'$. So $f' = (x-r)^{e-1}\bigl(eu + (x-r)u'\bigr)$, and the bracket has the value $e\,u(r) \ne 0$ at $r$. So $(x-r)$ occurs exactly $e - 1$ times in $f'$, and not at all if $e = 1$. As $f' \ne 0$ has the degree $n - 1$, the $e - 1$ add up to at most $n - 1$. So there are at least $2n - (n-1) = n + 1$ *different* points. At all of them $f - g$ vanishes. But its degree is at most $n$. So $f - g = 0$.

Modulo $p$ it is false: $x$ and $x^p$ both vanish only at $0$, and both take the value $1$ only at $1$, for $x^p - 1 = (x-1)^p$. The derivative of $x^p$ is $0$, and this is where the proof breaks.
:::

:::try divides
**The derivative as a divisor.** Which complex polynomials that are not constant are divisible by their own derivative? Then find a polynomial modulo $p$ that is divisible by its derivative and is not of this kind.
+++ A hint
How often is each root of $f$ in $f'$? What is the degree of the quotient?
+++ Ours
Let $f = f' \cdot k$. The degree of $k$ is $1$. If $x - r$ occurs $e \ge 1$ times in $f$, it occurs exactly $e - 1$ times in $f'$, as we have calculated for the two polynomials with the same marks. So it occurs once in $k$. So $f$ has only one root, and $f = c(x - r)^n$. All these are divisible by their derivative.

Modulo $p$ we can take $x^p - x$. Its derivative is $-1$, and this divides everything. It has the $p$ different roots $0, 1, \dots, p-1$.
:::

:::try artinschreier
**A root that is moved by one.** Let $K = \mathbb{F}_p(t)$ and $f = x^p - x - t$. Show that $f$ has no multiple root, that with $a$ also $a + 1$ is a root, and that $f$ is irreducible over $K$.
+++ A hint
Let a factor have the degree $d$ with $0 < d < p$. What is the sum of its roots?
+++ Ours
$f' = -1$ has no root. So $f$ has no multiple root. $(a+1)^p - (a+1) = a^p + 1 - a - 1 = t$. So the roots are $a, a+1, \dots, a+p-1$.

Let $f$ have a factor over $K$ of the degree $d$, $0 < d < p$, with leading coefficient $1$. The sum of its roots is $da$ plus a remainder modulo $p$, and up to the sign it is a coefficient. So $da$ is in $K$, and so is $a$, since $d \ne 0$ in $K$. Let $a = \frac uv$ with polynomials $u$, $v$ in $t$ without a common factor. Then $u^p - uv^{p-1} = tv^p$. So each irreducible factor of $v$ divides $u^p$, and there is none. So $v$ is constant and $a$ a polynomial with $a^p - a = t$. If $a$ is constant, the left side is constant. If not, its degree is divisible by $p$. Both are impossible.
:::

:::try weights
**Weights from slopes.** Let $f = (x - r_1) \cdots (x - r_n)$ with $n \ge 2$ different roots in some field. Then no $f'(r_i)$ is $0$. Show that
$$\frac{r_1^k}{f'(r_1)} + \dots + \frac{r_n^k}{f'(r_n)}$$
is $0$ for $k = 0, 1, \dots, n-2$ and $1$ for $k = n-1$.
+++ A hint
Find the polynomial of degree at most $n - 1$ that has the value $r_i^k$ at each $r_i$, in two ways.
+++ Ours
$f_i = \frac f{x - r_i}$ is a polynomial of degree $n - 1$ with leading coefficient $1$. It is $0$ at all $r_j$ with $j \ne i$, and $f_i(r_i) = f'(r_i)$, by differentiating $f = (x - r_i)f_i$. So the polynomial
$$\sum_i \frac{r_i^k}{f'(r_i)}\,f_i$$
has the value $r_i^k$ at each $r_i$, and its degree is at most $n - 1$. The same is true for $x^k$, if $k \le n-1$. Two such polynomials that agree at $n$ points are equal. Now compare the coefficients in front of $x^{n-1}$. On the left it is the sum that we look for, on the right it is $0$ for $k < n - 1$ and $1$ for $k = n - 1$.
:::

## The question of Grothendieck

Take a system $Y' = AY$ for $n$ unknown functions, where the entries of the square matrix $A$ are fractions in $x$ with rational coefficients. A *full set* of solutions consists of $n$ solutions whose determinant is not $0$. Suppose that modulo nearly all primes there is a full set among the fractions. Is there then a full set of algebraic solutions? One solution other than $0$ would not be enough: $u' = 0$, $v' = v$ has the solution $(1, 0)$ modulo each prime, but no full set of algebraic solutions. Nicholas Katz proved it in 1972 for the equations that come from geometry, and it has been proved for many other families since. On 29 December 2026 [a proof of all cases was announced](https://en.wikipedia.org/wiki/Grothendieck%E2%80%93Katz_p-curvature_conjecture), with a version for the computer.

:::answer 3
**What does it mean that a derivative is zero?** Say what it means for a function, for a root, for a number that is adjoined to a field as a root of a polynomial, and what they have in common.
:::

:::ours
**Our answer.** It means that nothing moves *in the first order*. Whether this is the same as standing still depends on where one is.

For a function on an interval of the real line it is the same, and so it is for fractions over the rational numbers. Where $p$ ones are $0$, all fractions in $x^p$ have the derivative $0$. They play the part of the constants, and over them $K(x)$ has only the dimension $p$. This is why one can decide modulo $p$ whether $y' = ay$ has a solution other than $0$ among the fractions: one begins with $u = 1$ and replaces $u$ by $u' - au$, $p$ times. There is such a solution exactly if the result is $0$.

At a root of a polynomial other than $0$ it means that the root is there more than once. An irreducible polynomial has such a root only if its derivative is $0$ altogether, and then all roots are repeated.

Let a number $a$ be adjoined to a field $M$, and let $f$ be its *minimal polynomial over $M$*. The slopes $w$ in $M(a)$ that $a$ can have are the solutions of $f'(a)\,w = -f^D(a)$, where $D$ tells the slopes in $M$. If $f'$ is not $0$, the equation holds $a$ fast: there is exactly one slope, and if $M$ stands still, it is $0$. Then $a$ can only jump to another root, if there is one, and this may lie outside $M(a)$. If $f'$ is $0$, there are fewer places than the degree promises. Then the slopes in $M$ decide: if $f^D$ is not $0$, $a$ can have no slope at all, and if it is $0$, $a$ can have any. If $M$ stands still, the second is true, and $a$ can glide freely.

And to see what the derivative does not see, one looks at the higher powers of the step. A polynomial that stands still for all these eyes is constant.
:::
