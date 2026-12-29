---
id: ana.ineq.cauchy-schwarz
status: draft
reading:
  - id: dev.lin.nearest.length.at-most-three
    says: The same inequality for vectors, with lengths and angles.
says: |-
  Let $a_1, \dots, a_n$ and $b_1, \dots, b_n$ be real numbers. Then
  $$\Bigl(\sum_{i=1}^n a_i b_i\Bigr)^2 \le \Bigl(\sum_{i=1}^n a_i^2\Bigr) \Bigl(\sum_{i=1}^n b_i^2\Bigr) .$$
  The two sides are equal **exactly** when the lists are *proportional*, that is, when $a_i b_j = a_j b_i$ for all $i$ and $j$.
needs: 'Sums of finitely many real numbers, and that the square of a real number is never negative.'
techniques:
  - atom: tech.a-square-is-never-negative
    name: Find the square in the difference
    says: 'If one side of an inequality is never larger than the other, try to write the difference as a sum of squares. Then you also see when the sides are equal.'
  - atom: tech.scale-to-size-one
    name: Scale it to size one
    says: 'Suppose that both sides change by the same factor when a list is multiplied by a positive number, and that the list still satisfies all that was supposed. Then you may choose its size, if it is not all zero. Choose it so that the formula becomes short.'
  - name: Split each term in two
    says: 'To bound a sum from above, write each term as a product $a_i b_i$ in such a way that you know the two sums of squares. If you look for the least value of one of these sums, the other one and the sum of the products have to be known. The skill is in the splitting.'
neighbours:
  stronger:
    items:
      - atom: lin.nearest.cauchy-schwarz
        name: The inequality for vectors
        says: '$|\langle v, w \rangle| \le \lVert v \rVert \, \lVert w \rVert$ for every inner product, real or complex, of any dimension. Integrals of products of continuous functions on a closed bounded interval are a case.'
      - atom: ana.ineq.holder
        name: Hölder’s inequality
        says: 'For lists without negative numbers. In place of two squares there are two powers $p, q > 1$ with $\frac1p + \frac1q = 1$. For $p = q = 2$ it is ours.'
  weaker:
    items:
      - atom: ana.ineq.amgm-two
        name: $xy \le \left(\frac{x + y}2\right)^2$
        says: 'For $x, y \ge 0$ take the lists $(\sqrt x, \sqrt y)$ and $(\sqrt y, \sqrt x)$. For other real numbers it holds too, by the square of $x - y$.'
  elsewhere:
    items:
      - atom: lin.svd.gram
        name: The determinant of all inner products is at least $0$
        how: this is a case of it
        says: 'For two vectors this determinant is $\lVert v \rVert^2 \lVert w \rVert^2 - |\langle v, w \rangle|^2$. For three or more vectors one gets new inequalities.'
      - atom: ana.hilbert.uncertainty
        name: Heisenberg’s inequality
        how: carried over to integrals
        says: 'If $\int f^2 = 1$, then $\int x^2 f(x)^2\,dx$ and $\int f''(x)^2\,dx$ cannot both be small. A function that is concentrated near $0$ has a large derivative. The heart of the proof is our inequality, for integrals.'
  confused:
    items:
      - atom: ana.ineq.chebyshev-sum
        name: Chebyshev’s sum inequality
        says: 'It bounds $\sum a_i b_i$ from *below*, if both lists are arranged from small to large. Ours bounds it from above, and the order of the positions plays no part.'
      - atom: ana.ineq.rearrangement
        name: The rearrangement inequality
        says: 'It compares the sums that one gets from the *same* two lists in different orders. It does not compare them with the sizes of the lists.'
  next:
    items:
      - atom: ana.ineq.minkowski
        name: The triangle inequality for lists
        says: 'For lists with the length $\sqrt{\sum a_i^2}$ it follows by multiplying out the square of the length of a sum.'
---

## How alike are two tastes?

:::note
![tastes]
*Three lists as arrows.* Only the marks for the first two of the four films are drawn here, so the lengths show only a part of the loudness. The long arrow has the direction of yours and is twice as long, because every mark is doubled.
:::

You and a friend have seen the same four films. Each of you gives marks: positive for films you liked, negative for films you did not, and $0$ for “I don't care”.

| | first | second | third | fourth |
| --- | --- | --- | --- | --- |
| you | $3$ | $1$ | $-2$ | $2$ |
| your friend | $1$ | $1$ | $-2$ | $0$ |

How alike are your tastes? Multiply the marks for each film and add up: $3 + 1 + 4 + 0 = 8$. A film that both of you like, or that both dislike, makes the sum larger. A film that one of you likes and the other dislikes makes it smaller. A film to which one of you gives $0$ changes nothing. But is $8$ much? A third person, who has your taste and always shouts, gives $6, 2, -4, 4$, and the sum with your marks is $36$. So the sum also depends on how loudly people speak. What is the largest sum that two people with given loudness can reach at all?

The inequality answers this. Measure the loudness of a list by the sum of its squares. Yours is $18$, and your friend's is $6$. So the square of the sum is at most $18 \cdot 6 = 108$. It is $64$. Now one can say how alike the tastes are, with a number that does not depend on loudness:

$$\frac{8}{\sqrt{18}\,\sqrt{6}} \approx 0.77 .$$

This quotient always lies between $-1$ and $1$, for any two lists, if neither is all zero. For the third person it is $\frac{36}{\sqrt{18}\,\sqrt{72}} = 1$. The value $1$ occurs only when one list is a positive multiple of the other. It is how many programs compare tastes, texts and pictures.

| One list | The other list | What the inequality says |
| --- | --- | --- |
| your marks, not all $0$ | the marks of a friend, not all $0$ | the likeness lies between $-1$ and $1$ |
| the coordinates of an arrow in the plane, not the zero arrow | those of another such arrow | the cosine of the angle lies between $-1$ and $1$ |
| $n \ge 1$ numbers | $1, 1, \dots, 1$ | the square of the mean is at most the mean of the squares |
| what one quantity deviates from its mean, in $n$ measurements | the same for a second quantity | the *correlation* lies between $-1$ and $1$, if neither quantity is the same in all measurements |
| $\sqrt{x_1}, \dots, \sqrt{x_n}$, for positive numbers | $\frac1{\sqrt{x_1}}, \dots, \frac1{\sqrt{x_n}}$ | $\sum x_i \cdot \sum \frac1{x_i} \ge n^2$ |

::drills apply

## The move it allows

The numbers $x$, $y$ and $z$ are positive, with $x + y + z = 1$. How small can

$$\frac1x + \frac4y + \frac9z$$

become? Two sums stand here, one that we know and one that we want. Look for two lists that have them as their sums of squares. They are $\left(\sqrt x, \sqrt y, \sqrt z\right)$ and $\left(\frac1{\sqrt x}, \frac2{\sqrt y}, \frac3{\sqrt z}\right)$. In the products the unknown numbers disappear, and what is left is $1 + 2 + 3 = 6$. So

$$\begin{aligned} 6^2 &\le (x + y + z)\left(\frac1x + \frac4y + \frac9z\right) \\ &= \frac1x + \frac4y + \frac9z . \end{aligned}$$

The sum is at least $36$. Can it be $36$? The condition for equality tells us where to look. The lists must be proportional, so $x : y : z = 1 : 2 : 3$. This gives $x = \frac16$, $y = \frac13$ and $z = \frac12$, and indeed $6 + 12 + 18 = 36$.

This is how the inequality is used almost everywhere: *split each term into two factors, so that each sum of squares is one that you know or one that you want to estimate.* If the condition for equality can be satisfied by numbers that are allowed, as here, the bound is the best one. If it cannot, nothing is decided yet: perhaps one can still come as near to the bound as one likes.

::drills split

## Three proofs

Write $A = \sum a_i^2$, $B = \sum b_i^2$ and $C = \sum a_i b_i$. The claim is $C^2 \le AB$. If one of the lists is all zero, both sides are $0$ and the lists are proportional. So let $A > 0$ and $B > 0$.

**The best multiple.** Try to imitate the list $a$ by a multiple $tb$ of the other one. The error is

$$\sum (a_i - t b_i)^2 = A - 2tC + t^2 B ,$$

and a sum of squares is not negative. This holds for each $t$. It can also be written as $B\left(t - \frac CB\right)^2 + A - \frac{C^2}B$. So the error is smallest for $t = \frac CB$, and there it is $A - \frac{C^2}B$. So $C^2 \le AB$. If the two are equal, the smallest error is $0$. Then $a = tb$, and the lists are proportional.

**All pairs.** Do not estimate, but calculate what is missing. Multiply out the squares on the right and collect the terms:

$$AB - C^2 = \sum_{i < j} (a_i b_j - a_j b_i)^2 .$$

A sum of squares is not negative. And it is $0$ exactly when each of them is $0$, which is the condition that the lists are proportional.

**Size one.** If a list is multiplied by a positive number, both sides of the inequality change by the same factor. So we may suppose that $A = B = 1$. From $(|a_i| - |b_i|)^2 \ge 0$ we get $|a_i b_i| \le \frac12(a_i^2 + b_i^2)$ for each position by itself. Add up:

$$|C| \le \sum |a_i b_i| \le \tfrac12(1 + 1) = 1 .$$

If $|C| = 1$, then $\sum (a_i - C b_i)^2 = 1 - 2C^2 + C^2 = 0$, so $a = Cb$.

If the lists are proportional, multiply $a_i b_j = a_j b_i$ by $a_i b_j$ and add over all pairs. This gives $AB = C^2$, so there is equality.

::proofs schwarz-three

:::note
*One square, three places.* The first proof looks at whole lists, the second at pairs of positions, the third at single positions.
:::

All three say that some square is not negative. They differ in what is squared. The first two even speak of the same number, up to the factor $B$. The sum of squares for the best multiple is

$$\begin{aligned} \sum_i \Bigl(a_i - \frac CB\, b_i\Bigr)^2 &= \frac{AB - C^2}B \\ &= \frac1B \sum_{i < j} (a_i b_j - a_j b_i)^2 . \end{aligned}$$

So the gap in the inequality is $B$ times the smallest error. It measures how badly $a$ can be imitated by a multiple of $b$.

*The best multiple* never looks at a position. It uses only that one may multiply out, and that squares add up to something that is not negative. So the same calculation holds for every inner product with real values, and for integrals of continuous real functions $f$ and $g$ over an interval from $u$ to $v$ with $u < v$. There too $\int g^2$ is $0$ only if $g$ is $0$ everywhere, because a continuous function that is not $0$ at a point is not $0$ near it either. So there is equality exactly if one of the functions is a multiple of the other. For functions that jump one must take more care: the squares must have finite integrals, and equality only says that one function is a multiple of the other outside a set of measure $0$.

*All pairs* gives an equation, not only an inequality. The equation holds for numbers from any commutative ring, for instance for remainders modulo $7$, where “larger” has no meaning. But it needs positions.

*Size one* turns an inequality about sums into one about two numbers. Put another inequality about two numbers in its place, such as $xy \le \frac{x^3}3 + \frac{2 y^{3/2}}3$ for $x, y \ge 0$, and measure the sizes to match: scale the lists, without negative numbers, so that $\sum a_i^3 = 1$ and $\sum b_i^{3/2} = 1$. Then $\sum a_i b_i \le \frac13 + \frac23 = 1$. This is the theorem of Hölder for the powers $3$ and $\frac32$. For other powers $p$ and $q$ one needs $xy \le \frac{x^p}p + \frac{y^q}q$.

| If one asks for … | the best multiple | all pairs | size one |
| --- | --- | --- | --- |
| integrals of continuous functions in place of sums | the same calculation | has no positions $i$ and $j$ to add over; one needs a double integral | the same, with the estimate at each point |
| the exact gap | $B$ times the smallest error | a sum of squares | not by the estimate of the terms; for lists of size one it is $\sum (a_i - C b_i)^2$ |
| other powers than squares | gives nothing | gives nothing | gives Hölder’s inequality |
| numbers that cannot be compared | gives nothing | the equation remains | gives nothing |

::drills which-proof

## No word can be spared

The first proof uses little of the lists. All it needs is a product $\langle a, b \rangle$ with real values that behaves like $\sum a_i b_i$ in three ways. Here is the proof for such a product. Take one of the three away, and say which line falls first.

::bench ana.ineq.cauchy-schwarz

In the theorem on lists the word that is easily forgotten is “real”. For complex numbers the squares may cancel. Take $a = (1, i)$ and $b = (1, 0)$. Then $\sum a_i^2 = 1 - 1 = 0$ and $\sum a_i b_i = 1$, and $1 \le 0$ is false. One has to use $|a_i|^2$ and $|b_i|^2$ in place of the squares on the right, and $\left|\sum a_i b_i\right|^2$ on the left. Then the inequality is true again.

And “proportional” is not quite the same as “$a$ is a multiple of $b$”. If $b$ is all zero and $a$ is not, the lists are proportional and there is equality, $0 = 0$. But $a$ is no multiple of $b$. It is $b$ that is a multiple of $a$.

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write counting-pairs proof | Friends in a group
In a group of $n \ge 1$ people some know each other, and this is mutual. Person $i$ knows $d_i$ others, and there are $m$ pairs of people who know each other. Show that
$$\sum_{i=1}^n d_i^2 \ge \frac{4m^2}n .$$
When are the two sides equal?
+++ hint
What is $\sum d_i$? Which list has a sum of products that is just this sum?
+++
Each pair is counted twice in $\sum d_i$, so $\sum d_i = 2m$. Use the inequality for the lists $(d_1, \dots, d_n)$ and $(1, \dots, 1)$. It says $(2m)^2 \le n \sum d_i^2$.

The sides are equal exactly when the lists are proportional, that is, when $d_i \cdot 1 = d_j \cdot 1$ for all $i$ and $j$. So everybody knows the same number of others.
:::

:::write triangle proof | A detour is not shorter
For a list $a$ write $\lVert a \rVert = \sqrt{\sum a_i^2}$. Show that $\lVert a + b \rVert \le \lVert a \rVert + \lVert b \rVert$ for any two lists of $n$ real numbers.
+++ hint
Compare the squares of the two sides.
+++
With $A$, $B$ and $C$ as above, $\lVert a + b \rVert^2 = \sum (a_i + b_i)^2 = A + 2C + B$. By the inequality $C \le |C| \le \sqrt A\,\sqrt B$. So
$$\begin{aligned} \lVert a + b \rVert^2 &\le A + 2\sqrt A\,\sqrt B + B \\ &= \left(\lVert a \rVert + \lVert b \rVert\right)^2 . \end{aligned}$$
Both $\lVert a + b \rVert$ and $\lVert a \rVert + \lVert b \rVert$ are at least $0$, so the inequality holds for them as well.
:::

::problem x.ana.inequalities-two.triangle-roots
