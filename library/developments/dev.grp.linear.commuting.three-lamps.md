---
id: dev.grp.linear.commuting.three-lamps
title: What commutes with a matrix?
status: draft
commission: the reading "what-commutes" of the inquiry "gl" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.linear.commuting.three-lamps/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Three lamps stand in a row, each on or off. At every tick each pattern moves one place to the left, and the leftmost lamp leaves the row. On the right a new lamp is added. It is on exactly if one, and only one, of the first two lamps was on. Write $1$ for on and $0$ for off. Then the tick is

$$(a, b, c) \mapsto (b, c, a + b) ,$$

with sums modulo $2$. Begin with $001$ and watch:

$$001 \to 010 \to 101 \to 011 \to 111 \to 110 \to 100 \to 001 .$$

[All seven patterns with some light come up][^wheel], and then it begins anew.

[^wheel]: ![wheel]
  The seven patterns with some light, each with an arrow to the next.

Now somebody shows you another rule $h$, which also turns patterns into patterns. It respects sums, $h(x + y) = h(x) + h(y)$, and it can be undone. And you notice that it does not matter whether $h$ comes before the tick or after it: the result is the same.

:::write guess line | Write your guess
There are $168$ rules that respect sums and can be undone. How many of them have this property, about? A few, half of them, nearly all?
:::

## One pattern tells all

Let $g$ be the tick. We look for the invertible matrices $h$ over the field with two elements with $hg = gh$.

:::pause
Suppose you know $h(001)$. What is $h(010)$? And $h(101)$?
+++
$010$ is $g(001)$. So $h(010) = hg(001) = gh(001)$: apply the tick to what you know. And $h(101) = g^2h(001)$.
:::

Every pattern with some light is $g^k(001)$ for some $k$. So $h$ is known completely from the one value $h(001)$. This value is not $000$, since $h$ can be undone. *So there are at most seven such rules.*

And seven are easy to find. Let the clock tick once, twice, up to six times, or not at all. The rules $1, g, g^2, \dots, g^6$ commute with $g$. They are different, because they send $001$ to different patterns. So these are all. *Among the rules that can be undone, the only ones for which the order does not matter are the ticks themselves.*

What made this work? One vector, moved again and again by $g$, reached every vector except $0$. And $h$ sends $0$ to $0$ in any case.

## A vector that carries the whole space

Let $F$ be a field and $g$ an $n \times n$ matrix over $F$. A vector $v$ is called [*cyclic* for $g$](/read/dev.lin.annihilate.cyclic.move-the-list) if $v, gv, g^2v, \dots$ span $F^n$. It need not run through all vectors. It is enough that every vector is a combination of these.

:::pause
Let $v$ be cyclic and $w$ any vector. Show that there is exactly one matrix $h$ with $hg = gh$ and $hv = w$.
+++
*At most one.* $h(g^kv) = g^khv = g^kw$. So $h$ is known on vectors that span the space.

*At least one.* As $v$ is cyclic, $w = c_0v + c_1gv + \dots + c_kg^kv$ for some numbers $c_i$. Take $h = c_0 + c_1g + \dots + c_kg^k$. It commutes with $g$, and $hv = w$.
:::

The second half says more than we asked. *Every matrix that commutes with $g$ is a polynomial in $g$*, if there is a cyclic vector. And then all these matrices also commute with one another. (The invertible matrices that commute with $g$ form a group. It is called the *centraliser* of $g$.)

Which of them can be inverted? If $h$ commutes with $g$ and is invertible, it carries $v, gv, g^2v, \dots$ to $hv, ghv, g^2hv, \dots$, and these span the space as well. So $hv$ is cyclic, too. Conversely, let $w = hv$ be cyclic. Then there is also a matrix $h'$ that commutes with $g$ and has $h'w = v$. Now $h'h$ commutes with $g$ and sends $v$ to $v$, as the identity does. So $h'h = 1$.

:::atom grp.invertible.commuting-matrices | Between two cyclic vectors there is exactly one commuting matrix
Let $F$ be a field, $n \ge 1$, and let $g$ be an $n \times n$ matrix over $F$ that has a cyclic vector. For every two cyclic vectors $v$ and $w$ of $g$ there is exactly one invertible matrix $h$ with $hg = gh$ and $hv = w$, and every invertible matrix that commutes with $g$ carries cyclic vectors to cyclic vectors.

So if $F$ is finite, as many invertible matrices commute with $g$ as $g$ has cyclic vectors.
:::

This is [the pattern of the ordered bases](/read/dev.grp.linear.count.coin-tosses) once more: a group that moves some things to each other, each to each in exactly one way. The group has as many elements as there are things. *To count matrices, count vectors.*

The tool also tells when a starting pattern $v$ is not enough. Here is the reason. The pattern $001$ and its next two images begin with $001$, with $01$ and with $1$, whatever the rule $g$ is, so they are independent. If $v, gv, g^2v$ do not span everything, some sum of one or more of them is $0$. The same sum of $1, g, g^2$ is a matrix that commutes with $g$ and sends $v$ to $0$. It is not the zero matrix, because it does not send $001$ to $0$.

::live grp-linear/own-lamps

## Only its powers?

Back to the tick of the beginning, $g(a, b, c) = (b, c, a + b)$. Every invertible matrix that commutes with it is a power of it. It is tempting to expect this of every matrix. But take $g = \operatorname{diag}(1, 2)$ over the field with $5$ elements.

:::pause
How many powers has $g$? How many invertible matrices commute with it? Count cyclic vectors.
+++
$2, 4, 3, 1$ are the powers of $2$ modulo $5$, so $g$ has $4$ different powers.

The vectors $(x, y)$ and $g(x, y) = (x, 2y)$ are independent exactly if $xy \ne 0$. So there are $4 \cdot 4 = 16$ cyclic vectors, and $16$ invertible matrices that commute with $g$. They are the invertible diagonal matrices.
:::

So the powers are always among the commuting matrices, and in general they are not all. What is true, if there is a cyclic vector, is the statement with *polynomials* in $g$. The tick of the beginning is special, because it moves one vector through *all* vectors but $0$. (Other rules for the lamps need not do this.) Then every cyclic vector is some $g^kv$, and so every commuting invertible matrix is a power.

::drills commute

## The sizes of the classes

Now we can complete a table. The invertible $2 \times 2$ matrices over a field with $q$ elements fall into [$q^2 - 1$ conjugacy classes](/read/dev.grp.linear.normal-form.moved-off-its-line). How large are they? [The size of the class of $g$ is the number of all invertible matrices, divided by the number of those that commute with $g$.](/read/dev.grp.actions.orbit-counting.conjugates)

Let $g$ not be scalar. In the plane a vector $v$ is cyclic exactly if $gv$ is not a multiple of $v$. In other words, *$v$ is not $0$ and does not lie on a line that $g$ maps into itself.* Such a $v$ exists.

:::pause
Let $g$ keep $r$ lines. How many cyclic vectors are there? Which values can $r$ have?
+++
Each kept line has $q - 1$ vectors other than $0$, and two lines share only $0$. So there are $q^2 - 1 - r(q - 1)$ cyclic vectors.

[A matrix that keeps three lines of the plane is scalar.](/read/dev.grp.linear.lines.fourth-line) So $r$ is at most $2$. [The table of the classes](/read/dev.grp.linear.normal-form.moved-off-its-line) shows which values occur. There are always classes with $r = 0$ and with $r = 1$, and there are $\frac{(q - 1)(q - 2)}2$ with $r = 2$. So $r = 2$ occurs exactly if $q > 2$. For $q = 2$ each line has only one vector other than $0$. An invertible matrix that keeps two lines then fixes a basis, and it is the identity.
:::

| lines that $g$ keeps | invertible commuting matrices | size of the class |
|---|---|---|
| $r = 0$ | $q^2 - 1$ | $q(q - 1)$ |
| $r = 1$ | $q^2 - q$ | $q^2 - 1$ |
| $r = 2$ (only for $q > 2$) | $(q - 1)^2$ | $q(q + 1)$ |

The last column is the number $(q^2 - 1)(q^2 - q)$ of all invertible matrices, divided by the middle one. For $q = 3$ there are $2$ scalar matrices, and $2$, $1$ and $3$ classes with $r = 1, 2, 0$. Test it: $2 \cdot 1 + 2 \cdot 8 + 1 \cdot 12 + 3 \cdot 6 = 48$.

::drills classes

## A field inside the matrices

The case $r = 0$ deserves a second look. Let $g$ be a $2 \times 2$ matrix that keeps no line. Let $K$ be the set of *all* matrices that commute with $g$, the zero matrix included. Sums and products of such matrices commute with $g$ again. They also commute with one another, because each of them is a polynomial in $g$.

:::pause
Let $h$ be in $K$ and not $0$. Why can $h$ be inverted? Look at the vectors $x$ with $hx = 0$.
+++
If $hx = 0$, then $h(gx) = g(hx) = 0$. So $g$ maps the set of these $x$ into itself. This set is $\lbrace 0 \rbrace$, a line, or the whole plane. It is not a line, because $g$ keeps none. It is not the whole plane, because $h \ne 0$. So it is $\lbrace 0 \rbrace$, and $h$ is invertible. Its inverse commutes with $g$, too.
:::

One can add and multiply in $K$ and divide by everything except $0$, and the order of a product does not matter. *$K$ is a field, made of matrices.*

:::atom grp.linear.nonsplit-torus-of-gl2 | What commutes with a matrix that keeps no line
Let $F$ be a field, and let $g$ be a $2 \times 2$ matrix over $F$ that maps no line through $0$ into itself. The matrices that commute with $g$ are the matrices $\alpha + \beta g$ with $\alpha, \beta \in F$. With matrix sums and products they form a field. It contains the multiples of the identity as a copy of $F$.

If $F$ has $q$ elements, this field has $q^2$ elements. Its elements other than $0$ are the powers of one of them, and they move every vector other than $0$ to every other one in exactly one way.
:::

For the real numbers take the quarter turn $g$. It keeps no line, and $g^2 = -1$. The matrix $\alpha + \beta g$ sends $(x, y)$ to $(\alpha x - \beta y, \beta x + \alpha y)$, if $g$ turns to the left. This is what the multiplication by $\alpha + i\beta$ does with $x + iy$. So if $\alpha$ and $\beta$ are not both $0$, it is a turn of the plane, combined with stretching by $\sqrt{\alpha^2 + \beta^2}$, and the field is the field of complex numbers. *So the complex numbers are what commutes with a quarter turn.*

The seven ticks fit in here. With the zero matrix they are a field with $8$ elements, inside the $3 \times 3$ matrices over the field with two elements.

:::note
*In every dimension.* For every $n \ge 1$ and every field with $q$ elements there is an invertible $n \times n$ matrix over this field whose powers move one vector through all $q^n - 1$ vectors other than $0$. It is called a [*Singer cycle*](/atom/grp.linear.singer-cycle). It rests on the fact that there is a field with $q^n$ elements.
:::

:::write whole-proof proof | The lamps in general
Let $g$ be an $n \times n$ matrix over the field with two elements, $n \ge 1$. Suppose that $g$, applied again and again to some vector $v \ne 0$, runs through all $2^n - 1$ vectors other than $0$ before it returns to $v$. Prove without looking back that exactly $2^n - 1$ invertible matrices commute with $g$, and that they are the powers of $g$.
+++ hint
Where can a commuting matrix send $v$?
+++
Put $N = 2^n - 1$. The vectors $v, gv, \dots, g^{N-1}v$ are all vectors other than $0$, and $g^Nv = v$. So the image of $g$ contains all vectors, and $g$ is invertible. The powers $1, g, \dots, g^{N-1}$ commute with $g$, are invertible, and are different, since they send $v$ to different vectors.

Conversely, let $h$ be invertible with $hg = gh$. Then $hv \ne 0$, so $hv = g^iv$ for some $i$ with $0 \le i < N$. For every $k$ we have $h(g^kv) = g^khv = g^kg^iv = g^i(g^kv)$. So $h$ and $g^i$ agree on all vectors other than $0$, and on $0$ too. Hence $h = g^i$.
:::

:::recall guess
There are only $7$, the ticks themselves. One value, $h(001)$, tells the whole rule. This was your guess about the $168$ rules:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the images of one vector $v$ under $g$ span the space, a matrix that commutes with $g$ is known from what it does to $v$. It is a polynomial in $g$, and it may send $v$ anywhere.
- The invertible ones carry cyclic vectors to cyclic vectors, each to each in exactly one way. So over a finite field one counts them by counting vectors.
- It is a special case that every invertible matrix which commutes with $g$ is a power of $g$.
- Over a finite field, take an invertible $2 \times 2$ matrix that is not scalar. The number of lines that it keeps decides how many invertible matrices commute with it, and so how large its class is.
- If a matrix of size two keeps no line, what commutes with it is a field.
:::

## Problems

::problem x.grp.invertible.round-shift

:::write no-single-vector proof | When no single vector is enough
Let $F$ be a field with $q$ elements, $q > 2$, and let $a \ne 1$ be another element of $F$, not $0$. Let $g = \operatorname{diag}(1, 1, a)$.

(a) Show that $g$ has no cyclic vector.

(b) Which $3 \times 3$ matrices commute with $g$? How many of them are invertible?

(c) Suppose that an $n \times n$ matrix over a field commutes only with matrices that commute with one another. In (b) this fails. Show that it holds whenever there is a cyclic vector, and find the number of *all* matrices, invertible or not, that commute with a matrix of size $n$ over $F$ that has a cyclic vector. Compare with (b).
+++ hint
(a) $g$ satisfies an equation of degree two.
+++
(a) $(g - 1)(g - a) = 0$. So $g^2v$ is a combination of $v$ and $gv$ for every $v$, and then so are $g^3v, g^4v$ and so on. Two vectors do not span a space of dimension three.

(b) If $h$ commutes with $g$, it maps the vectors with $gx = x$ to such vectors, and those with $gx = ax$ too. These are the plane of the first two axes and the third axis. So $h$ consists of a $2 \times 2$ block and one number, and all such matrices commute with $g$. There are $(q^2 - 1)(q^2 - q)(q - 1)$ invertible ones.

(c) With a cyclic vector every commuting matrix is a polynomial in $g$, and polynomials in $g$ commute with one another. The $h$ with $hg = gh$ correspond to the vectors $w = hv$, and $w$ may be any vector. So there are exactly $q^n$ of them, for $n = 3$ that is $q^3$. In (b) there are $q^4 \cdot q = q^5$. *Here no single vector carries the space. More matrices commute with $g$, and they do not all commute with one another.* For example, let $E_{12}$ and $E_{21}$ have a single $1$, in the first row and second column and in the second row and first column. Both commute with $g$, but $E_{12}E_{21} = \operatorname{diag}(1, 0, 0)$ and $E_{21}E_{12} = \operatorname{diag}(0, 1, 0)$.
:::
