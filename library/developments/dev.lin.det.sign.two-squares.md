---
id: dev.lin.det.sign.two-squares
title: Why must an area have a sign?
status: draft
commission: the reading "why-has-area-sign" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.sign.two-squares/checks/
mathematics: dev.lin.det.sign.two-squares/mathematics.yaml
raised: 2027-01-02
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

:::pause
Suppose that somebody gives each parallelogram another number $D(v, w)$, so that $D(v, w + w') = D(v, w) + D(v, w')$ always holds. What is $D(v, 0)$? What do $D(v, w)$ and $D(v, -w)$ have to do with each other?
+++
From $0 = 0 + 0$ one gets $D(v, 0) = D(v, 0) + D(v, 0)$, so $D(v, 0) = 0$. And $w + (-w) = 0$. So $D(v, w) + D(v, -w) = 0$.
:::

So $D(v, -w) = -D(v, w)$. *If the numbers over $v$ add up for all $w$, and none of them is negative, then all of them are $0$.* So unless both squares are to be worth nothing, one of them must get a negative number.

Which one? Here one will say: the one below. But if $v$ stands upright, its line has no "below". For every vector $v$ somebody would have to say which side of its line is the negative one, and then all these choices would have to fit together, also when it is $v$ that is cut into a sum. These are infinitely many choices, and nobody has told us how to make them.

## Where slides lead

So let us leave the addition aside, and ask what else we know about areas. Two things are beyond doubt.

*Sliding.* Add a multiple of one side to the other side. Then one edge of the parallelogram slides along its own line. Base and height stay the same, and so does the area. For every real $c$
$$D(v, w + cv) = D(v, w) = D(v + cw, w) .$$

*Stretching.* If one side is made $c$ times as long, with $c > 0$, the area becomes $c$ times as large:
$$D(cv, w) = c \cdot D(v, w) = D(v, cw) .$$

What happens if a side is turned round, with $c = -1$, we do not say. The usual area obeys both rules.

Now take $v = (3, 1)$ and $w = (1, 2)$, and use slides only. Can you get the first side to $(1, 0)$ and the second one upright, so that a box on this base is left? And what happens if the same two sides are named in the other order?

::live lin-det/own-landing

With numbers it goes like this. Subtract $2w$ from $v$. Now $v = (1, -3)$. Subtract this $v$ from $w$. Now $w = (0, 5)$. Add $\frac35w$ to $v$. Now $v = (1, 0)$, and the box has the area $5$.

In the other order we begin with $v = (1, 2)$ and $w = (3, 1)$. Subtract $3v$ from $w$, which gives $(0, -5)$, and add $\frac25w$ to $v$, which gives $(1, 0)$. Again the box has the height $5$. But [this one hangs below the line][^boxes].

[^boxes]: ![boxes]
  The same two sides, in two orders, and the boxes to which slides lead.

*Nobody has put in a sign, and still there are two kinds.* Perhaps we only slid badly the second time?

:::pause no
Can other slides bring the sides $v = (1, 2)$ and $w = (3, 1)$ to a box that stands above the line?
+++
While $w$ slides, it moves parallel to $v$. So it never gets to the other side of the line of $v$. If at the beginning the shorter turn from $v$ to $w$ goes to the right, it still does so afterwards. In the same way $v$ stays on its side of the line of $w$, and the turn from $v$ to $w$ keeps its sense. For a box above the line this turn goes to the left.
:::

*A slide moves one side parallel to the other, so it never crosses the other's line.* If the shorter turn from $v$ to $w$ goes to the left, the box stands above, and if it goes to the right, the box hangs below.

:::pause
Do the same three slides with letters, for $v = (a, b)$ and $w = (c, d)$ with $c \ne 0$. At which height does the box end?
+++
Add $\frac{1 - a}cw$ to $v$. Then $v = (1, b')$ with $b' = b + \frac{(1 - a)d}c$. Subtract $cv$ from $w$. Then $w = (0, h)$ with
$$\begin{aligned} h = d - cb' &= d - bc - (1 - a)d \\ &= ad - bc . \end{aligned}$$
If $h \ne 0$, a multiple of this $w$ added to $v$ gives $(1, 0)$.
:::

The box ends at the height $ad - bc$. If $c = 0$ and $ad \ne 0$, first add $v$ to $w$, and then go on in the same way. And no other slides lead to another height, since a slide does not change this number:
$$a(d + tb) - b(c + ta) = ad - bc ,$$
and in the same way for the other side. The number $ad - bc$ is called the *determinant* of the matrix with the columns $v$ and $w$.

If $ad - bc = 0$, the two sides lie on one line. Then one of them is $0$, or a slide makes it $0$. Every other pair of sides, in its order, slides to exactly one box on the base $(1, 0)$. It stands above the line if $ad - bc > 0$, and it hangs below if $ad - bc < 0$. For $(3, 1)$ and $(1, 2)$ one could also stop at [a box][^other-box] with other sides, but the area is the same.

[^other-box]: Subtract $\frac13v$ from $w$, which gives $(0, \frac53)$, and $\frac35$ of this from $v$, which gives $(3, 0)$. The area is $3 \cdot \frac53 = 5$.

So the infinitely many choices have shrunk to two kinds. What shall they be worth?

## The worth of a lower box

Let $D$ be any rule that obeys sliding, and stretching by positive factors. A box of the height $h > 0$ above the line is the upper unit square, stretched. So it is worth $h$ times as much as this square. In the same way a box below is worth so many lower unit squares. So $D$ is known as soon as we know two numbers:
$$\begin{aligned} \alpha &= D\big((1, 0), (0, 1)\big) , \\ \beta &= D\big((1, 0), (0, -1)\big) . \end{aligned}$$

These are the two squares from the beginning. First they refuted a claim, and now *everything that is not flat slides to one of them, stretched*:
$$D(v, w) = \begin{cases} \alpha \cdot (ad - bc) & \text{if } ad - bc \ge 0 , \\ \beta \cdot |ad - bc| & \text{if } ad - bc < 0 . \end{cases}$$

If the two sides lie on one line, slides lead to a side $u$ and a side $0$. Twice $0$ is $0$, so $D(u, 0) = 2D(u, 0)$, and the value is $0$.

And each choice of $\alpha$ and $\beta$ is allowed. For $ad - bc$ does not change in a slide, and a positive factor of one side comes out of it.

:::pause
Which choice gives the usual area? What do you measure with $\alpha = 1$ and $\beta = 0$?
+++
The usual area is $\alpha = \beta = 1$. With $\alpha = 1$ and $\beta = 0$ one measures only the parallelograms in which the shorter turn from $v$ to $w$ goes to the left. All others count as nothing.
:::

So slides do not ask for a sign. An area without a sign is a sound idea, and nothing in it contradicts itself. Only the addition is still missing.

Let the upper square be worth $1$. How much must the lower one be worth, so that the areas over $w$ and $w'$ always add up to the area over $w + w'$? Draw what a parallelogram is worth over the height of its box, and try.

::live lin-det/own-worth

The heights themselves add up, whatever $v$ is, because $ad - bc$ is *linear* in $(c, d)$: sums in $(c, d)$ may be taken apart, and factors taken out. So we only need to look at the heights. If both boxes are on the same side, nothing goes wrong.

:::pause
Let the box for $w$ end at the height $p > 0$ and the box for $w'$ at $-q < 0$. By how much is $D(v, w) + D(v, w')$ larger than $D(v, w + w')$?
+++
The first two are worth $\alpha p + \beta q$. The box for $w + w'$ ends at $p - q$. If $p \ge q$, it is worth $\alpha(p - q)$, and the difference is $(\alpha + \beta)q$. If $p < q$, it is worth $\beta(q - p)$, and the difference is $(\alpha + \beta)p$.
:::

So if $w$ and $w'$ lie on different sides of the line of $v$, then
$$\begin{aligned} D(v, w) &+ D(v, w') \\ &= D(v, w + w') + (\alpha + \beta) \cdot m , \end{aligned}$$
where $m$ is the smaller one of the two heights, without its sign. Otherwise nothing is added to $D(v, w + w')$. The reason can be seen without letters. *One goes up by $w$ and down again by $w'$. The strip that one crosses twice is paid twice, once as an upper strip and once as a lower one. The sum $w + w'$ knows nothing of it.* With the usual area the strip costs $1 + 1$, and the sum of the areas is too large by twice the smaller one.

So *the areas add up exactly if the two squares cancel*, $\beta = -\alpha$. Then [the two half lines become one straight line][^bent], and
$$D(v, w) = \alpha \cdot (ad - bc) .$$
This adds up in the first side too, since $ad - bc$ is also linear in $(a, b)$. The choices that nobody knew how to make have been made by the slides. If $\alpha \ne 0$, the positive side of a line is the one to the left of $v$ for all $v$, or for all $v$ the one to the right. One square decides it.

[^bent]: ![bent]
  The worth over the height, if the upper square is worth $1$ and the lower one $1$, $0$ or $-1$.

::drills worth

## The other order

The same two sides in the other order gave a box below the line. For $ad - bc$ one sees it at once, since $cb - da = -(ad - bc)$. Still it is strange. Is it not the same parallelogram?

:::pause
Find three slides that lead from $(v, w)$ to $(-w, v)$.
+++
Add the first to the second, subtract the second from the first, add the first to the second:
$$\begin{aligned} (v, w) &\to (v, v + w) \\ &\to (-w, v + w) \to (-w, v) . \end{aligned}$$
[In a picture][^turn] one sees the pair turn.
:::

[^turn]: ![turn]
  Three slides. At the end $-w$ is the first side and $v$ the second. All four areas are equal.

By adding, subtracting and adding again slides can turn the pair. So $D(-w, v) = D(v, w)$ for every rule that slides do not change, the usual area included. But if the two sides do not lie on one line, slides cannot exchange them. *To name the sides in the other order is, for slides, the same as to turn one of them round.* And a side that is turned round points to the other side of the line. ([How much else can be done with slides alone](/read/dev.grp.linear.slides.turned-square) is a question of its own.)

So four wishes for a rule with sliding and positive stretching have come down to one equation, $\alpha + \beta = 0$:

- the areas over $w$ and $w'$ add up,
- the two squares on one line cancel,
- a factor comes out of a side also if it is negative,
- an exchange of the two sides changes the sign.

*Whoever wants one of them gets all four.*

Hermann Grassmann had multiplied directed segments in this way before he wrote [the foreword to his book of 1844](https://mathshistory.st-andrews.ac.uk/Extras/Grassmann_1844/). There he says that the product of a sum is the sum of the products, if one pays attention to their positive and negative values. And he says that one thing perplexed him at first: the factors may be exchanged only if one changes the sign.

## Walk round a meadow

What do we get for the sign? Let $D(v, w) = ad - bc$ from now on. A meadow is a triangle with the corners $P = (1, 1)$, $Q = (4, 2)$ and $R = (2, 5)$. Somebody stands at a post $O$ [outside of it][^post], and measures only triangles that have a corner at $O$. Half a parallelogram is a triangle. So for the side from $P$ to $Q$ they write down $\frac12D(P - O, Q - O)$. Then they do the same for the side from $Q$ to $R$ and for the one from $R$ to $P$.

[^post]: ![post]
  The large triangle over the side $QR$ contains the meadow and two pieces more. These belong to the other two sides, and there the walk goes round $O$ to the right.

:::pause
Calculate the three numbers and their sum for $O = (0, 0)$. Then do it again for $O = (2, 2)$, or for a post of your own.
+++
For $O = (0, 0)$ one gets $-1$, $8$ and $-\frac32$, and the sum is $\frac{11}2$. For $O = (2, 2)$ one gets $1$, $3$ and $\frac32$. The sum is $\frac{11}2$ again.
:::

The sum does not depend on the post. For multiply out. Since $D(O, O) = 0$ and $D(P, O) = -D(O, P)$,
$$\begin{aligned} &D(P - O, Q - O) \\ &\quad = D(P, Q) + D(O, P) - D(O, Q) . \end{aligned}$$
On a closed path each corner is once the end of a side and once the beginning of one. So everything that contains $O$ cancels. Now put the post at the corner $P$. Two of the triangles are flat, and the third one is the meadow. *So the sum is the area of the meadow, with its sign, wherever the post stands.* It is positive if the walk goes round the meadow to the left.

With sizes alone this fails. From $O = (0, 0)$ they add up to $1 + 8 + \frac32 = \frac{21}2$. Are there posts from which the sizes are enough? And which other numbers could one try for the triangles that lie to the right?

::live lin-det/own-walk

Here the sign appears a second time, and nobody has asked for areas over a sum of two vectors. Let a triangle count with $\beta$ times its area if the walk goes round $O$ to the right. Let $S$ be the sum for $\beta = -1$, and let $N$ be the area of all triangles to the right, seen from this post. The triangles to the left then have the area $S + N$, so the sum is
$$S + N + \beta N = S + (1 + \beta)N .$$
For our meadow $N = 0$ as long as the post stands in it, and $N > 0$ outside. So *only with $\beta = -1$ does it not matter where one stands.*

Meadows with more corners need nothing new. Cut the meadow along a diagonal, and walk round both parts. The diagonal is walked in both directions, and its two triangles cancel. So for a meadow that can be cut along diagonals into triangles, and for corners $(x_1, y_1), \dots, (x_n, y_n)$ in the order of a walk to the left, the area is
$$\begin{aligned} \tfrac12\big(&x_1y_2 - x_2y_1 + x_2y_3 - x_3y_2 \\ &+ \dots + x_ny_1 - x_1y_n\big) . \end{aligned}$$
This is called the *shoelace formula*. Carl Friedrich Gauss wrote to Wilhelm Olbers about such areas [on 20 October 1825][^gauss]. If areas are given by formulas, he said, then a negative value must have a good meaning too, and one has to define the word "area" so that one sees it.

[^gauss]: The letter is printed in the second volume on Olbers, [*Briefwechsel zwischen Olbers und Gauss*](https://archive.org/details/p2wilhelmolberss02olbeuoft), pages 431 and 432. Gauss had seen areas in this way for more than thirty years and had thought it was new, until he found a treatise by Meister that was almost unknown.

:::pause
Walk from $(0, 0)$ to $(2, 2)$, to $(2, 0)$, to $(0, 2)$ and back to $(0, 0)$. What is the sum? What has it measured?
+++
With the post at $(0, 0)$ the sides give $0$, $-2$, $2$ and $0$. The sum is $0$. The path crosses itself at $(1, 1)$ and has two loops, two triangles of area $1$. One is walked round to the right and the other to the left, so they cancel. For such a path the sum is not the size of a meadow. In his letter Gauss draws a figure whose border crosses itself once, and he gives it such an area too: the difference of its two parts.
:::

::drills walk

## Flying past the post

The meadow is gone, and only the post $O$ is left. A body flies past it, on a line that does not go through $O$. Let $p$ be the place of the body, seen from $O$, and let $u$ be the way that it makes in one second. If nothing acts on it, it makes the same way in each second. But at the end of a second it may get a push. Each push goes straight towards $O$ or straight away from it, and it may be as strong as one likes. It changes $u$ at once, and $p$ not at all. And in each second the line from $O$ to the body sweeps over a triangle. By strong pushes the body can come very near to $O$ or fly far away. Do the triangles become smaller and larger?

:::pause no
Can one choose the pushes so that the body turns back, and goes round $O$ in the other sense?
+++
Look at the pair $(p, u)$. In one second it becomes $(p + u, u)$, and in a push it becomes $(p, u + cp)$ with some number $c$. Neither changes $D(p, u)$, and the triangle of the next second has the area $\frac12D(p, u)$, up to the sign. This sign says in which sense the body goes round $O$.
:::

*To fly on is one slide, and to be pushed is the other.* A second adds the velocity $u$ to the place $p$. A push on the line through $O$ adds a multiple of $p$ to $u$. So $D(p, u)$ stays what it was, and [every triangle][^sky] has the area $\frac12D(p, u)$, with the same sign. However one pushes, the line to the body sweeps equal areas in equal times, and the body never begins to go round $O$ in the other sense.

[^sky]: ![sky]
  The body begins at the lower right. The six short arrows that start at the corners are the pushes, drawn at half their length, five towards $O$ and one away from it. All seven triangles have the same area.

Isaac Newton proved it in this way in his *Principia* of 1687, in [the first proposition on forces that point to a centre](https://en.wikisource.org/wiki/The_Mathematical_Principles_of_Natural_Philosophy_(1846)/BookI-II). He too lets the force act in single pushes, and compares triangles between parallel lines. Then he makes the times between the pushes smaller and smaller. So he explained what Johannes Kepler had found for the planets: [the line from the sun sweeps equal areas in equal times](/atom/ana.ode.kepler). For this it does not matter how strong the sun pulls, only that it pulls towards itself.

And a push $x$ in any other direction? Here one needs the addition:
$$D(p, u + x) = D(p, u) + D(p, x) .$$
A push to the left of the line from $O$ to the body makes the number larger, and a push to the right makes it smaller. In physics $D(p, u)$, times the mass of the body, is called its *angular momentum* round $O$.

## Over every field

The body and the boxes obeyed the same slides. In a slide one only adds a multiple of one vector to another, and for this one needs no above and no below, which belong to the real numbers. We would like to calculate in the same way over any field $K$. (Whoever has met no other field may think of the rational or the real numbers.) Many fields, for example the remainders after division by a prime number, know no above and no below. But one can add, subtract, multiply and divide in every field, and this is enough for the way to the box. We only need to say anew which factors may come out of a side. We take *all* of them. Over the real numbers this is the same as $\beta = -\alpha$, as we have seen.

:::atom lin.volume.plane | Two rules determine the area in a plane
Let $K$ be a field, let $V$ be a vector space over $K$ with a basis $e_1, e_2$, and let $D : V \times V \to K$ be any map with the following two properties.

(a) *Stretching*: $D(cv, w) = c\,D(v, w) = D(v, cw)$ for all $v, w \in V$ and $c \in K$.

(b) *Sliding*: $D(v, w + cv) = D(v, w) = D(v + cw, w)$ for all $v, w \in V$ and $c \in K$.

Then for all $a, b, c, d \in K$

$$\begin{aligned} &D(ae_1 + be_2,\; ce_1 + de_2) \\ &\quad = (ad - bc)\,D(e_1, e_2) . \end{aligned}$$

So $D$ is linear in each argument, although this was not assumed, and $D(v, v) = 0$ and $D(w, v) = -D(v, w)$ for all $v, w \in V$.
:::

The proof is the way to the box. Let $h = ad - bc$. If $h \ne 0$, the same slides as before lead from $(v, w)$ to $(e_1, he_2)$. So $D(v, w) = D(e_1, he_2) = h\,D(e_1, e_2)$. If $h = 0$, one of the two vectors is a multiple of the other, and a slide makes it $0$. Then the factor $0$ comes out, and the value is $0$.

The sums came by themselves, because $ad - bc$ is linear in $(a, b)$ and in $(c, d)$. *In a plane, once slides and all factors are allowed, the addition is no longer a wish. It is a consequence.*

::drills slide

The number $ad - bc$ satisfies both rules itself. Let us call every map with the two rules an *area function*. Then the theorem says: all area functions on a plane are multiples of one. If $D(e_1, e_2)$ is known, all is known.

The factor is a choice. Somebody has to say which parallelogram has the area $1$, just as somebody has to say how long a metre is. Over the real numbers this also settles which kind is the positive one. On a plane that is only a vector space nothing tells us. But the *quotient* of two areas needs no choice: if $D(v', w') \ne 0$, then $D(v, w) / D(v', w')$ is the same for every area function $D$ that is not the zero function.

Two more things do not depend on the choice. Let $D$ be an area function that is not the zero function. First, $D(v, w) = 0$ exactly if [$v$ and $w$ are dependent](/read/dev.lin.bases.basis.one-name). For if one is a multiple of the other, a slide makes it $0$. And if $v, w$ is a basis with $D(v, w) = 0$, then the formula for this basis makes $D$ zero everywhere. Second, for $v \ne 0$ the map $w \mapsto D(v, w)$ is a [linear functional](/read/dev.lin.dual.basis.three-heights), and its kernel is the line of $v$. Over the real numbers [all $w$ with $D(v, w) > 0$ lie on one side of this line][^sides], and all with $D(v, w) < 0$ on the other.

[^sides]: ![sides]
  The vector $v$ is fixed. The dot is the origin. The number at a line is the value of $D(v, w)$ for the vectors $w$ that end on it. To slide $w$ is to move it along its line.

::drills unit

:::write whole-proof proof | Two rules and a formula
Let $V$ be a vector space over a field $K$ with a basis $e_1, e_2$, and let $D : V \times V \to K$ satisfy

- $D(cv, w) = c\,D(v, w) = D(v, cw)$,
- $D(v, w + cv) = D(v, w) = D(v + cw, w)$

for all $v, w \in V$ and $c \in K$. Prove without looking back that $D(ae_1 + be_2, ce_1 + de_2) = (ad - bc)\,D(e_1, e_2)$.
+++
Let $v = ae_1 + be_2$, $w = ce_1 + de_2$ and $h = ad - bc$. A slide does not change $h$, for example $a(d + tb) - b(c + ta) = ad - bc$.

Let $h \ne 0$. If $c = 0$, then $a \ne 0$, and we add $v$ to $w$. So we may take $c \ne 0$. Add $\frac{1 - a}cw$ to $v$. Now $v = e_1 + b'e_2$. Subtract $cv$ from $w$. Now $w = d'e_2$, and since $h$ has not changed, $d' = h$. Subtract $\frac{b'}hw$ from $v$. Now $v = e_1$. So the value is $D(e_1, he_2) = h\,D(e_1, e_2)$.

Let $h = 0$. If $v = 0$, the value is $0 \cdot D(v, w) = 0$. If $v \ne 0$, then $w$ is a multiple of $v$: for $a \ne 0$ we have $d = \frac{bc}a$ and $w = \frac cav$, and for $a = 0$ we have $b \ne 0$, so $c = 0$ and $w = \frac dbv$. Subtract this multiple from $w$. The value is $D(v, 0) = 0$.
:::

## Where one sign is not enough

In the plane a line has two sides. This is why there were two kinds of parallelograms, and why one sign was enough. How is it in space?

:::pause no
In space take $v = (1, 0, 0)$, $w = (0, 1, 0)$ and $w' = (0, 0, 1)$. Can one give signs to the three areas over $v$, so that they add up?
+++
The parallelograms over $w$ and $w'$ are unit squares. The one over $w + w' = (0, 1, 1)$ is a rectangle with the sides $1$ and $\sqrt2$. But $\pm1 \pm 1$ is $2$, $0$ or $-2$, and never $\sqrt2$ or $-\sqrt2$.
:::

The third area is $\sqrt2$, and no signs make $1$ and $1$ into that. [The two squares][^book] are like two pages of a book that is half open. Closed, they lie on each other. Open and flat, they are our two squares, and they cancel. In between, no sign helps, because *around a line in space there are not two sides but a whole circle of directions*.

Do slides help, as they did in the plane? In each plane through the origin choose one of the two senses of turning. Let $D(v, w)$ be the area, with a plus if the shorter turn from $v$ to $w$ has the chosen sense, with a minus if it has the other one, and $0$ if $v$ and $w$ are dependent. This $D$ obeys slides, and every factor comes out of a side, also a negative one. For within one plane it is the area with a sign, which obeys both rules, and neither a slide nor a factor other than $0$ leaves the plane of two independent sides. If the sides are dependent, they stay so, and the value stays $0$. But the areas do not add up, as the two squares show. *Slides and factors settle each plane up to one factor, and they never lead from one plane to another.* This is where the theorem used that $V$ is a plane.

In space one takes three numbers for an area, and for them the addition holds again: this is [the product that remembers three shadows](/read/dev.lin.wedge.two.three-shadows).

[^book]: ![book]
  Two unit squares over $v$ that stand at a right angle to each other. The broken rectangle over $w + w'$ has the area $\sqrt2$.

But take three vectors in space, and keep two of them as a floor. For the third one there is again only an above and a below, and the heights over the floor add up like the heights over $v$. So for volumes in space, as for areas in the plane, one sign is enough.

## Which rule for more vectors?

Soon we want to measure such volumes, with three vectors in space and with $n$ vectors in dimension $n$. We shall ask that a volume be linear in each vector. What else? For two vectors we found two facts: equal vectors give $0$, and an exchange changes the sign. Is it the same, whichever of them one takes as a rule?

:::pause
Let $f(v, w)$ be linear in $v$ and in $w$, and $f(v, v) = 0$ for all $v$. Show that a slide does not change $f$, and that $f(w, v) = -f(v, w)$.
+++
$f(v, w + cv) = f(v, w) + c\,f(v, v) = f(v, w)$, and in the same way for the other side. The three slides of above give $f(v, w) = f(-w, v) = -f(w, v)$.

One can also put $v + w$ into both places: $0 = f(v + w, v + w) = f(v, w) + f(w, v)$, since $f(v, v)$ and $f(w, w)$ are $0$.
:::

So whoever has linearity, and $0$ for equal vectors, has slides and the change of sign as well. For a slide only adds a multiple of $f(v, v)$ or $f(w, w)$, and three slides turn $(v, w)$ into $(-w, v)$. And the other direction?

:::atom lin.volume.false-exchange | Does a change of sign give zero for equal vectors?
Let $K$ be a field, $V$ a vector space over $K$, and $f : V \times V \to K$ a map that is linear in each argument with $f(v, w) = -f(w, v)$ for all $v, w \in V$. Then $f(v, v) = 0$ for all $v \in V$.
:::

Put $w = v$. Then $f(v, v) = -f(v, v)$, so $2f(v, v) = 0$. Over the real numbers one divides by $2$ and is done. But in the field with two elements $2 = 0$, and there the claim is false: take $V = K$ and $f(x, y) = xy$. Since $-1 = 1$, the exchange "changes the sign". But $f(1, 1) = 1$.

So the rule for equal vectors is the stronger one. It says what one means, *a parallelogram without width has no area*, and it works over every field. A map that is linear in each argument and $0$ for equal arguments is called *alternating*. This is the rule that we shall take.

::drills sign

:::recall guess
Whoever gave one of the squares a minus sign was right, and could not have done anything else if areas are to add up. What a guess can hardly see is that this one sign settles all others. You wrote:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two sides that do not lie on one line slide, in their order, to a box on one fixed base, above the line or below it. It ends at the height $ad - bc$.
- Slides and positive stretching leave two numbers free, the worth of the upper square and the worth of the lower one. The areas add up exactly if the two cancel.
- The sign says in which sense one turns from the first side to the second. So an exchange of the sides changes it.
- With the sign one can measure a meadow from any post. What one counts too much on one side, one takes away on another.
- In a plane over any field, slides and the rule for every factor force $ad - bc$ up to one factor, the choice of a unit. In space they do not force the areas to add up.
- For more vectors the rule will be: linear in each vector, and $0$ if two vectors are equal. The change of sign follows, and over some fields it says less.
:::

*What comes next?* [Three vectors in space span a slanted box. Are all volumes multiples of one, too?](/read/dev.lin.det.unique.twenty-seven-terms)

## Problems

:::write two-worths short | Two worths
In the real plane a rule $D$ does not change in a slide, and positive factors come out of each side. The sides $(1, 0), (0, 1)$ give $2$, and the sides $(1, 0), (0, -1)$ give $3$. Let $v = (1, 2)$, $w = (3, 1)$ and $w' = (0, 1)$. Find $D(v, w)$, $D(v, w')$ and $D(v, w + w')$. By how much do the first two together miss the third, and can one see this number without calculating the three values?
+++
The heights are $1 \cdot 1 - 2 \cdot 3 = -5$ and $1 \cdot 1 - 2 \cdot 0 = 1$, and for $w + w' = (3, 2)$ it is $2 - 6 = -4$. So the values are $15$, $2$ and $12$. The first two together are $5$ too large. And $5 = (2 + 3) \cdot 1$: the strip of height $1$ is paid once as an upper one and once as a lower one.
:::

:::write is-it-area short | Two values and a formula
A map $D$ gives a real number to every two vectors of the real plane. It is linear in each of them, $D\big((1, 0), (0, 1)\big) = 1$ and $D\big((0, 1), (1, 0)\big) = -1$. Is $D(v, w) = ad - bc$ for all $v = (a, b)$ and $w = (c, d)$?
+++
Not necessarily. Multiply out, with $e_1 = (1, 0)$ and $e_2 = (0, 1)$:
$$\begin{aligned} D(v, w) &= ac\,D(e_1, e_1) + ad - bc \\ &\quad + bd\,D(e_2, e_2) . \end{aligned}$$
Nothing is said about $D(e_1, e_1)$ and $D(e_2, e_2)$. So $ad - bc + ac$ is such a map too, and it gives $1$ for $v = w = (1, 0)$. That an exchange changes the sign was given only for one pair. The formula holds exactly if both missing values are $0$.
:::

:::write triangle proof | A triangle on squared paper
On squared paper the corners of the squares are the points with whole coordinates. Can one draw a triangle with three equal sides whose corners are three such points? And is there one in space, with three whole coordinates for each corner?
+++
One may try for a long time, and get triangles that are nearly right. Angles are hard to compare on squared paper. But the area can be had in two ways.

*On paper there is none.* Let the corners be $P$, $Q$, $R$. The area is half the size of $D(Q - P, R - P)$. All coordinates are whole, so this is a whole number or half of one. Now let $s > 0$ be the length of the sides. By the theorem of Pythagoras $s^2$ is a sum of two squares of whole numbers, so it is whole. The height is $\frac{\sqrt3}2s$, and the area is $\frac{\sqrt3}4s^2$. So $\sqrt3$ would be a quotient of two whole numbers, and it is not.

*In space there is one.* The points $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$ have the distance $\sqrt2$ from each other. The proof breaks at the area, because in space the area of such a triangle need not be a whole number or half of one.
:::

:::write other-rules proof | Another rule for stretching
Let $K$ be a field, and let $\chi : K \to K$ be a function with $\chi(ab) = \chi(a)\chi(b)$ for all $a, b$ and $\chi(0) = 0$. Find all maps $D : K^2 \times K^2 \to K$ with
$$D(v, w + cv) = D(v, w) = D(v + cw, w)$$
and
$$D(cv, w) = \chi(c)\,D(v, w) = D(v, cw)$$
for all $v, w \in K^2$ and $c \in K$. Which of them are linear in each side?
+++
Let $e_1 = (1, 0)$, $e_2 = (0, 1)$, $v = (a, b)$, $w = (c, d)$ and $h = ad - bc$.

*The maps are $D(v, w) = \chi(ad - bc) \cdot r$ with any $r \in K$.* The way to the box uses only slides. So for $h \ne 0$ the value is $D(e_1, he_2) = \chi(h)\,D(e_1, e_2)$. For $h = 0$ a slide makes one side $0$, and then the factor $\chi(0) = 0$ comes out. So $D$ has this form with $r = D(e_1, e_2)$. Conversely $ad - bc$ does not change in a slide and gets the factor $c$ in a stretch. So $\chi(ad - bc)\,r$ obeys both rules.

*Which are linear?* The zero map is. Let $D$ be another one. Then $r \ne 0$, and $\chi$ is not the zero function, so $\chi(1) = 1$. If $D$ is linear in the second side, then $\chi(h)\,r = D(e_1, he_2) = h\,D(e_1, e_2) = h\,r$. So $\chi(h) = h$ for all $h$, and this is the determinant again. So with another rule for stretching there is no linear map but $0$.

Over the real numbers $\chi(c) = |c|$ gives the usual area, and $\chi(c) = c^2$ gives the square of the determinant.
:::

:::write no-stretching proof | Without stretching
A rule $D$ gives a real number to every two vectors of the real plane. A slide does not change it, and $D(v, w + w') = D(v, w) + D(v, w')$ for all $v, w, w'$. Nobody says anything about stretching. But $D(v, w)$ is never negative if the shorter turn from $v$ to $w$ goes to the left. Find all these rules.
+++
One would like to take out a factor, as we have always done, and this is not allowed. What is left are slides. So ask first how far slides alone lead.

*$D$ depends only on the height.* Let $e_1 = (1, 0)$, $e_2 = (0, 1)$ and $h = ad - bc$ for $v = (a, b)$, $w = (c, d)$. If $h \ne 0$, slides lead to $(e_1, he_2)$, so $D(v, w) = f(h)$ with $f(h) = D(e_1, he_2)$. If $h = 0$, slides lead to $(u, 0)$ or to $(0, u)$. Here $D(u, 0) = 0$ because of the addition. And $D(0, u) = D(u, u) = D(u, 0) = 0$ by two slides. So $D(v, w) = f(h)$ also for $h = 0$, with $f(0) = 0$.

*$f$ adds.* $f(s + t) = D(e_1, se_2 + te_2) = f(s) + f(t)$. So $f(nt) = nf(t)$ for whole $n$, and from this $f(q) = q\,f(1)$ for every fraction $q$.

*$f$ grows.* For $t > 0$ the turn from $e_1$ to $te_2$ goes to the left, so $f(t) \ge 0$. So for $s < t$ we have $f(t) = f(s) + f(t - s) \ge f(s)$. Let $x$ be real. For fractions $q \le x \le q'$ the value $f(x)$ lies between $q\,f(1)$ and $q'f(1)$. Since $q$ and $q'$ can be taken as near to $x$ as one likes, $f(x) = x\,f(1)$.

So $D(v, w) = \alpha \cdot (ad - bc)$ with $\alpha = f(1) \ge 0$, and all these maps have the wanted properties. *Stretching comes out by itself, if one knows which parallelograms are not negative.*
:::
