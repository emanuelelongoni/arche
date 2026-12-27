---
id: dev.lin.det.sign.two-squares
title: Why must an area have a sign?
status: draft
commission: the reading "why-has-area-sign" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.sign.two-squares/checks/
mathematics: dev.lin.det.sign.two-squares/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two vectors $v$ and $w$ in the plane span a parallelogram. Keep $v$ and take two vectors $w$ and $w'$ for the other side. It would be good if the areas added up: the area over $v$ and $w + w'$ should be the area over $v$ and $w$ plus the area over $v$ and $w'$.

Often this is so. [In the first picture][^add] all three parallelograms stand on the same side $v$, and their heights add up.

[^add]: ![add]
  The parallelograms over $v$ with the sides $w$ and $w'$ on the left, and with the side $w + w'$ on the right. The base is the same, and the heights add up.

:::write guess line
Now take $v = (1, 0)$, $w = (0, 1)$ and $w' = (0, -1)$. Draw the parallelograms. Do the areas add up? If not, how could one save the rule?
:::

## Two squares on one line

:::atom lin.volume.false-unsigned | Do the areas of parallelograms add up without a sign?
For $v, w \in \mathbb{R}^2$ let $A(v, w) \ge 0$ be the area of the parallelogram with the sides $v$ and $w$. Then $A(v, w + w') = A(v, w) + A(v, w')$ for all $v, w, w' \in \mathbb{R}^2$.
:::

This is false. Take $v = (1, 0)$, $w = (0, 1)$ and $w' = (0, -1)$ again. The vectors $w$ and $w'$ give two unit squares, one above the line of $v$ and one below. The sum of the areas is $2$. But $w + w' = 0$, and the parallelogram over $v$ and $0$ has no area at all.

There are two ways out. One can give up the rule, or one can give one of the squares the area $-1$. We take the second. *The price for the addition of areas is that they may be negative.* What do we get for it?

::live lin-det/own-area show=add

## Stretch and slide

Let us forget the addition for a moment, and ask what else we know about areas. Write $D(v, w)$ for the area that we are looking for. If one side is made three times as long, the area becomes three times as large. And if a side slides along its own line, then base and height stay the same, and so does the area:

$$D(v, w + cv) = D(v, w) .$$

:::aloud
$D(v, w)$ | D of v and w
$w'$ | w prime
$D : V \times V \to K$ | D, from V cross V to K
:::

[^slides]: ![slides]
  First the upper side slides along its own line, parallel to $v$, until $w$ is upright. Then the right side slides along its own line, until $v$ lies flat. All three areas are equal.

With these two rules, and with the area of a rectangle, one can calculate. Take $v = (3, 1)$ and $w = (1, 2)$. Subtract $\frac13 v$ from $w$. This gives $w' = (0, \frac53)$. Now subtract $\frac35 w'$ from $v$. This gives $v' = (3, 0)$. [After two slides][^slides] a rectangle is left, with the area $3 \cdot \frac53 = 5$.

Now we add one thing. The rule of stretching shall hold for *every* factor, also for negative ones. For the factor $-1$ it says $D(-v, w) = -D(v, w)$: if a side is turned round, the area changes its sign. This is where the sign goes in. The rest is done by the same steps as in the example, with letters and over every field.

:::atom lin.volume.plane | Two rules determine the area in a plane
Let $K$ be a field, let $V$ be a vector space over $K$ with a basis $e_1, e_2$, and let $D : V \times V \to K$ be any map with the following two properties.

(a) *Stretching*: $D(cv, w) = c\,D(v, w) = D(v, cw)$ for all $v, w \in V$ and $c \in K$.

(b) *Sliding*: $D(v, w + cv) = D(v, w) = D(v + cw, w)$ for all $v, w \in V$ and $c \in K$.

Then for all $a, b, c, d \in K$

$$D(ae_1 + be_2,\; ce_1 + de_2) = (ad - bc)\,D(e_1, e_2) .$$

So $D$ is linear in each argument, although this was not assumed, and $D(v, v) = 0$ and $D(w, v) = -D(v, w)$ for all $v, w \in V$.
:::

:::pause
Prove the formula for $a \ne 0$, with two slides, as in the example.
+++
Subtract $\frac ca$ times the first vector from the second. The second vector becomes $h\,e_2$ with $h = d - \frac{bc}a$. So the value is $h\,D(ae_1 + be_2, e_2)$. Now subtract $b\,e_2$ from the first vector. What remains is $h\,D(ae_1, e_2) = ha\,D(e_1, e_2)$, and $ha = ad - bc$.
:::

If $a = 0$, one cannot divide by $a$. Then the first vector is $b\,e_2$. Take out the factor $b$. Now the first vector is $e_2$, and one slide removes the part $d\,e_2$ from the second. So $bc\,D(e_2, e_1)$ is left. It remains to see what happens when two vectors change places.

:::pause
Get from $D(e_2, e_1)$ to $D(e_1, e_2)$ by slides and a stretch. Hint: begin with $D(e_2, e_1) = D(e_2, e_1 + e_2)$.
+++
Subtract the second vector from the first, and then add the first to the second:

$$\begin{aligned} D(e_2, e_1 + e_2) &= D(-e_1, e_1 + e_2) \\ &= D(-e_1, e_2) = -D(e_1, e_2) . \end{aligned}$$

So the exchange costs a sign. With this the formula holds for $a = 0$ too: $bc\,D(e_2, e_1) = -bc\,D(e_1, e_2)$.
:::

::live lin-det/own-area show=slide

Look at what has happened. We put in slides, and stretching by every factor. Addition was not mentioned. It *came out*, because $ad - bc$ is linear in $(c, d)$ and in $(a, b)$. It also came out that an exchange of the two sides costs a sign. So the sign that would save the addition, and the sign for a side that is turned round, are the same sign.

::drills slide

## One area up to a factor

The number $ad - bc$ is called the *determinant* of the matrix with the columns $(a, b)$ and $(c, d)$. It satisfies both rules itself, as one checks in a line. Let us call every map with the two rules an *area function*. Then the theorem says: *all area functions on a plane are multiples of one.* If $D(e_1, e_2)$ is known, all is known.

The factor is a choice. Somebody has to say which parallelogram has the area $1$, just as somebody has to say how long a metre is. On a plane that is only a vector space nothing tells us. But the *quotient* of two areas needs no choice: if $D(v', w') \ne 0$, then $D(v, w) / D(v', w')$ is the same for every area function $D$ that is not the zero function.

Two more things do not depend on the choice. Let $D$ be an area function that is not the zero function. First, $D(v, w) = 0$ exactly if [$v$ and $w$ are dependent](/read/dev.lin.bases.basis.one-name). For if one is a multiple of the other, a slide makes it $0$. And if $v, w$ is a basis with $D(v, w) = 0$, then the formula for this basis makes $D$ zero everywhere. Second, over the real numbers and for $v \ne 0$, the sign says on which side of the line of $v$ the vector $w$ lies: [all $w$ with $D(v, w) > 0$ lie on one side][^sides], and all with $D(v, w) < 0$ on the other.

[^sides]: ![sides]
  The vector $v$ is fixed. The dot is the origin. The number at a line is the value of $D(v, w)$ for the vectors $w$ that end on it.

:::pause
Let $v \ne 0$ be fixed, and $D$ not the zero function. What kind of map is $w \mapsto D(v, w)$? What does the rule of sliding say about it?
+++
It is a [linear functional](/read/dev.lin.dual.basis.three-heights), with the line of $v$ as its kernel. Its level lines are parallel to $v$. The rule of sliding says that the value stays the same if $w$ moves along such a line.
:::

::drills unit

## Which rule for more vectors?

Soon we want to measure volumes, with three vectors in space and with $n$ vectors in dimension $n$. We shall ask that a volume be linear in each vector. What else? For two vectors we found two facts: equal vectors give $0$, and an exchange changes the sign. Is it the same, whichever of them one takes as a rule?

:::pause
Let $f(v, w)$ be linear in $v$ and in $w$, and $f(v, v) = 0$ for all $v$. Show that $f(w, v) = -f(v, w)$. Hint: $f(v + w, v + w)$.
+++
$0 = f(v + w, v + w) = f(v, v) + f(v, w) + f(w, v) + f(w, w) = f(v, w) + f(w, v)$.
:::

And the other direction?

:::atom lin.volume.false-exchange | Does a change of sign give zero for equal vectors?
Let $K$ be a field, $V$ a vector space over $K$, and $f : V \times V \to K$ a map that is linear in each argument with $f(v, w) = -f(w, v)$ for all $v, w \in V$. Then $f(v, v) = 0$ for all $v \in V$.
:::

Put $w = v$. Then $f(v, v) = -f(v, v)$, so $2f(v, v) = 0$. Over the real numbers one divides by $2$ and is done. But in the field with two elements $2 = 0$, and there the claim is false: take $V = K$ and $f(x, y) = xy$. Since $-1 = 1$, the exchange "changes the sign". But $f(1, 1) = 1$.

So the rule for equal vectors is the stronger one. It says what one means, *a parallelogram without width has no area*, and it is the one that works over every field. We shall take it.

::drills sign

:::write whole-proof proof | Two rules and a formula
Let $V$ be a vector space over a field $K$ with a basis $e_1, e_2$, and let $D : V \times V \to K$ satisfy

- $D(cv, w) = c\,D(v, w) = D(v, cw)$,
- $D(v, w + cv) = D(v, w) = D(v + cw, w)$

for all $v, w \in V$ and $c \in K$. Prove without looking back that $D(ae_1 + be_2, ce_1 + de_2) = (ad - bc)\,D(e_1, e_2)$.
+++ hint
Treat the case $a \ne 0$ first. For $a = 0$ you need $D(e_2, e_1)$.
+++
Let $a \ne 0$. Subtract $\frac ca$ times the first vector from the second: $ce_1 + de_2 - \frac ca(ae_1 + be_2) = h\,e_2$ with $h = d - \frac{bc}a$. So the value is $D(ae_1 + be_2, h\,e_2) = h\,D(ae_1 + be_2, e_2)$. Subtract $b$ times the second vector from the first: $h\,D(ae_1, e_2) = ha\,D(e_1, e_2) = (ad - bc)\,D(e_1, e_2)$.

Let $a = 0$. Then $D(be_2, ce_1 + de_2) = b\,D(e_2, ce_1 + de_2) = b\,D(e_2, ce_1) = bc\,D(e_2, e_1)$, where $d$ times the first vector was subtracted from the second. And

$$\begin{aligned} D(e_2, e_1) &= D(e_2, e_1 + e_2) = D(-e_1, e_1 + e_2) \\ &= D(-e_1, e_2) = -D(e_1, e_2) . \end{aligned}$$

So the value is $-bc\,D(e_1, e_2)$, and this is $(ad - bc)\,D(e_1, e_2)$ for $a = 0$.
:::

:::recall guess
This was your guess about the two squares:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If areas over a common side are to add up, some of them must be negative.
- Slides, and stretching by every factor, also by a negative one, force the formula $ad - bc$ up to one factor. The addition comes out by itself, and so does the sign for an exchange.
- The factor is the choice of a unit. The quotient of two areas needs no choice, if the second is not $0$.
- For more vectors the rule will be: linear in each vector, and $0$ if two vectors are equal. The change of sign follows, and over some fields it says less.
:::

## Problems

:::write triangle proof | A triangle on squared paper
On squared paper the corners of the squares are the points with whole coordinates. Can one draw a triangle with three equal sides whose corners are three such points?

For $v = (a, b)$ and $w = (c, d)$ in $\mathbb{R}^2$ let $D(v, w) = ad - bc$. The size of $D(v, w)$, without the sign, is the usual area of the parallelogram, because the usual area also stays the same in a slide, a stretch by $c$ gives it the factor $|c|$, and the unit square has the area $1$.

(a) Let $P, Q, R$ be points of the plane. Show that $\frac12 D(Q - P, R - P) = \frac12\big(D(P, Q) + D(Q, R) + D(R, P)\big)$. What do the three summands on the right mean in a picture?

(b) Show that the area of a triangle whose corners have whole coordinates is a whole number or half a whole number.

(c) Answer the question.

(d) And in space, with three whole coordinates?
+++ hint
For (c): calculate the area of a triangle with three equal sides of length $s$ in another way. What do you know about $s^2$?
+++
(a) By linearity $D(Q - P, R - P) = D(Q, R) - D(Q, P) - D(P, R) + D(P, P)$, and this is $D(Q, R) + D(P, Q) + D(R, P)$. The summands are, up to the factor $\frac12$, the areas of the triangles that the origin forms with the three sides, each with its sign. If the origin lies outside, some have the opposite sign to the whole, and the parts outside of the triangle cancel.

(b) The triangle is half of the parallelogram with the sides $Q - P$ and $R - P$. These have whole coordinates, so $D(Q - P, R - P)$ is a whole number.

(c) No. Let $s$ be the length of the sides, $s > 0$. By the theorem of Pythagoras $s^2$ is a sum of two squares of whole numbers, so it is a whole number. The height is $\frac{\sqrt3}2 s$, so the area is $\frac{\sqrt3}4 s^2$. By (b) this would be a rational number. Then $\sqrt3$ would be rational, and it is not.

(d) In space it is possible: the points $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$ have the distance $\sqrt2$ from each other. The proof breaks at (b), since a triangle in space need not have an area that is half a whole number.
:::

:::write other-rules proof | Another rule for stretching
Keep the rule of sliding, $D(v, w + cv) = D(v, w) = D(v + cw, w)$, and change the rule of stretching.

(a) Let $D : \mathbb{R}^2 \times \mathbb{R}^2 \to \mathbb{R}$ satisfy $D(cv, w) = |c|\,D(v, w) = D(v, cw)$ for all real $c$. Which functions are these? Are they linear in each argument?

(b) Let $K$ be a field, and let $\chi : K \to K$ be a function with $\chi(ab) = \chi(a)\chi(b)$ for all $a, b$ and $\chi(0) = 0$. Find all $D : K^2 \times K^2 \to K$ that satisfy the rule of sliding and $D(cv, w) = \chi(c)\,D(v, w) = D(v, cw)$.

(c) Take for granted that $\det(AB) = \det A \cdot \det B$ for square matrices of the same size. Which other functions of a matrix respect products in this way? Use (b) to find some, and give two examples over the real numbers.
+++ hint
Where did the proof of the formula use the rule of stretching? How often does a factor come out?
+++
Let $e_1 = (1, 0)$ and $e_2 = (0, 1)$.

(a) They are the functions $D(v, w) = |ad - bc| \cdot D(e_1, e_2)$, for $v = (a, b)$ and $w = (c, d)$. This is (b) with $\chi(c) = |c|$. If $D(e_1, e_2) \ne 0$, they are not linear: for $v = (1, 0)$ the vectors $w = (0, 1)$ and $w' = (0, -1)$ both have the value $D(e_1, e_2)$, and their sum has the value $0$. For $D(e_1, e_2) = 1$ this is the usual area, without a sign.

(b) If $D$ is such a function, one follows the old proof. For $a \ne 0$ the same slides give $\chi(h)\,\chi(a)\,D(e_1, e_2) = \chi(ha)\,D(e_1, e_2) = \chi(ad - bc)\,D(e_1, e_2)$. For $a = 0$ one gets $\chi(b)\chi(c)\,D(e_2, e_1)$, and the slides give $D(e_2, e_1) = D(-e_1, e_2) = \chi(-1)\,D(e_1, e_2)$. Together this is $\chi(-bc)\,D(e_1, e_2)$. So $D(v, w) = \chi(ad - bc)\,D(e_1, e_2)$ in every case.

Conversely, for every $r \in K$ the function $\chi(ad - bc)\,r$ satisfies both rules, because $ad - bc$ does not change in a slide and gets the factor $c$ in a stretch.

(c) The function $\chi(\det A)$ of a matrix $A$ respects products, since $\chi$ and $\det$ do. Over the real numbers $|\det A|$ and $(\det A)^2$ are examples.
:::
